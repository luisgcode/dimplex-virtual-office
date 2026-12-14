import * as THREE from "three";
import { GLTFLoader } from "three/addons/loaders/GLTFLoader.js";
import { MeshoptDecoder } from "three/addons/libs/meshopt_decoder.module.js";
import * as SkeletonUtils from "three/addons/utils/SkeletonUtils.js";
import { RoomEnvironment } from "three/addons/environments/RoomEnvironment.js";
import { EffectComposer } from "three/addons/postprocessing/EffectComposer.js";
import { RenderPass } from "three/addons/postprocessing/RenderPass.js";
import { GTAOPass } from "three/addons/postprocessing/GTAOPass.js";
import { OutputPass } from "three/addons/postprocessing/OutputPass.js";
import * as BufferGeometryUtils from "three/addons/utils/BufferGeometryUtils.js";

(async function(){
"use strict";
window.__voStarted = true;
var stage = document.getElementById("stage");
var fallback = document.getElementById("fallback");
var loadingEl = document.getElementById("loading");
var T = THREE;
function fail(msg){ loadingEl.hidden = true; fallback.textContent = msg; fallback.hidden = false; }

/* ---------- world time ----------
   Everyone watching sees the same office at the same moment, like one shared game world. The office runs on one
   clock: the server's clock (read once from the Date header of this page, so a wrong clock on the viewer's machine
   does not matter) shown in Toronto time, whatever time zone the viewer is in.
   ?time=16:45 and ?day=fri still override it for testing. */
var WORLD_OFF = 0;
try {
  var wAc = typeof AbortController === "function" ? new AbortController() : null, wTo = setTimeout(function(){ if (wAc) wAc.abort(); }, 2500);
  var wT0 = Date.now(), wRes = await fetch(location.href, { method:"HEAD", cache:"no-store", signal:wAc ? wAc.signal : undefined });
  clearTimeout(wTo);
  var wHd = wRes.headers.get("Date"), wSv = wHd ? Date.parse(wHd) : NaN;
  /* the header has whole seconds: take the middle of that second against the middle of the round trip */
  if (!isNaN(wSv)) { var wOff = wSv + 500 - (wT0 + Date.now()) / 2; if (Math.abs(wOff) >= 2000) WORLD_OFF = wOff; }
} catch (e) {}
var TZ_FMT = new Intl.DateTimeFormat("en-US", { timeZone:"America/Toronto", hourCycle:"h23", weekday:"short", year:"numeric", month:"numeric", day:"numeric", hour:"numeric", minute:"numeric", second:"numeric" });
var TZ_WD = { Sun:0, Mon:1, Tue:2, Wed:3, Thu:4, Fri:5, Sat:6 }, TZ_C = { s:NaN, p:null };
/* Toronto wall time of an instant: y, mo (1-12), d, h, mi, s, wd (0 = Sunday). Cached per second. */
function torontoAt(ms){
  var sec = Math.floor(ms / 1000);
  if (sec !== TZ_C.s) {
    var o = {}; TZ_FMT.formatToParts(new Date(sec * 1000)).forEach(function(x){ o[x.type] = x.value; });
    TZ_C.s = sec; TZ_C.p = { y:+o.year, mo:+o.month, d:+o.day, h:(+o.hour) % 24, mi:+o.minute, s:+o.second, wd:TZ_WD[o.weekday] };
  }
  return TZ_C.p;
}
var DAYQ = (function(){
  var s = location.search || "", q = /[?&]time=(\d{1,2}):(\d{2})/.exec(s), dq = /[?&]day=(sun|mon|tue|wed|thu|fri|sat)/i.exec(s), off = 0;
  if (q) { var n = torontoAt(Date.now() + WORLD_OFF); off = ((+q[1]) * 60 + (+q[2]) - (n.h * 60 + n.mi)) * 60000; }
  return { off:off, day:dq ? ["sun","mon","tue","wed","thu","fri","sat"].indexOf(dq[1].toLowerCase()) : -1 };
})();
/* "now" for the world, in ms: the server clock plus the ?time= override */
function WORLD_NOW(){ return Date.now() + WORLD_OFF + DAYQ.off; }
/* the world moment as a Date whose local fields are the Toronto wall time (so getHours, getDate, getMonth and getDay
   read Toronto values on any machine). Only for reading fields, never for getTime against the real clock. */
function worldDate(){
  if (SIM.on) { var q = SIM.day, sn = SIM.now; return new Date(q.y, q.mo - 1, q.d, Math.floor(sn / 3600), Math.floor(sn / 60) % 60, Math.floor(sn) % 60, Math.round((sn - Math.floor(sn)) * 1000)); }
  var ms = WORLD_NOW(), p = torontoAt(ms); return new Date(p.y, p.mo - 1, p.d, p.h, p.mi, p.s, ms - Math.floor(ms / 1000) * 1000);
}
/* world time in seconds since Toronto midnight of the world date: the clock every world system runs on.
   (On the two nights a year the clocks change it jumps an hour at 2 am, when the office is empty.) */
function WT(){ if (SIM.on) return SIM.now; var ms = WORLD_NOW(), p = torontoAt(ms); return p.h * 3600 + p.mi * 60 + p.s + (ms - Math.floor(ms / 1000) * 1000) / 1000; }
function worldDateKey(){ var p = torontoAt(WORLD_NOW()); return p.y * 10000 + p.mo * 100 + p.d; }
var WORLD_DATE = worldDateKey();
/* keyed randomness: the same keys give the same numbers for every viewer on the same day */
function hmix(h, v){
  h = Math.imul(h ^ (v >>> 0), 2654435761) >>> 0; h = Math.imul(h ^ (h >>> 16), 2246822507) >>> 0;
  h = Math.imul(h ^ (h >>> 13), 3266489909) >>> 0; return (h ^ (h >>> 16)) >>> 0;
}
function hkey(k){
  if (typeof k === "number") return Math.floor(k) >>> 0;
  var h = 2166136261; k = String(k); for (var i = 0; i < k.length; i++) h = Math.imul(h ^ k.charCodeAt(i), 16777619) >>> 0; return h;
}
function wrng(){
  var h = hmix(0x9e3779b9, dayKey());
  for (var i = 0; i < arguments.length; i++) h = hmix(h, hkey(arguments[i]));
  var r = seeded(h % 2147483646 + 1); r(); r(); return r;
}
/* ---------- the director ----------
   Everything the office people do (sitting, acts, trips, walks, chats) is decided by one simulation that runs on
   the world clock in fixed steps of SIM.DT seconds, from early morning, with one seeded random stream for the day.
   It never reads anything from the screen (meshes, animation blends, camera, frame rate), so the same date and time
   give the same office on every screen. On load it catches up from the start of the day; after that every frame
   only adds the steps up to the current world second. The drawing code then poses each person from that state
   (walks are a function of time along their path, acts and chats keep their start times). */
var SIM = { on:false, now:0, T:-1, DT:1, START:7 * 3600, rng:null, day:null, ticks:0, full:0 };
/* randomness: inside the director it is the day's seeded stream; anywhere else (pure looks) it is Math.random */
function R(){ return SIM.on ? SIM.rng() : Math.random(); }
/* the next world second each person needs a full director step (kept apart from the person objects, it is read
   for everyone at every step) */
var NAPS = new Float64Array(64), STEPS = new Float64Array(64);

/* ---------- team ---------- */
/* the people who work in Plytix: every Plytix question goes to them, the others never talk shop about it */
var PLYTIX_TEAM = { luis:1, debbie:1, stephanie:1 };
var PLYTIX_WHO = ["luis", "debbie", "stephanie"];
var PEOPLE = [
  { id:"erica", model:"erica", name:"Erica", role:"Manager, Marketing", side:1, z:-1.05, personality:"One of the bosses. Always heading to the next meeting.", topics:"Meetings, calendars and the next call", shirt:"#4a4d52", dot:"#3d6fb0", pants:"#1d1f24", skin:"#efcfbd", hair:"#6b4630", highlight:"#6b4630", style:"softwave", part:0, eyeColor:"#4a2c1c", vneck:true, alwaysSmile:true, sleeves:true, screen:"cal",
    blurb:"Her calendar has no empty squares. If her chair is empty, check the Meeting Room.",
    walker:{ sit:8, away:9, offset:0, text:{ sit:"Between meetings", out:"Off to another meeting", away:"In a meeting (again)", back:"Back for five minutes" } } },
  { id:"allyson", model:"allyson", name:"Allyson", role:"Manager, Marketing", side:1, z:0.8, personality:"One of the bosses. Back-to-back meetings, every single day.", topics:"Meetings and quick syncs", shirt:"#7a4d9e", pants:"#2b2833", skin:"#f3d2b6", hair:"#c9a05c", style:"wavy", sleeves:true, screen:"cal2",
    blurb:"Leaves for one meeting, comes back for a coffee, leaves for the next one.",
    walker:{ sit:6, away:11, offset:14, text:{ sit:"Back-to-back meetings", out:"Running to the next call", away:"Back-to-back meetings", back:"Back-to-back meetings" } } },
  { id:"stephanie", name:"Stephanie", model:"stephanie", role:"Flame products", side:1, z:2.65, personality:"Always solving fireplace issues.", topics:"Fireplaces and Flame products", shirt:"#141416", dot:"#e0703a", pants:"#1c2333", skin:"#f0d2c0", hair:"#1e1512", highlight:"#4a1f22", style:"softwave", part:-0.022, sleeves:false, puff:true, alwaysSmile:true, screen:"fire", glasses:true,
    status:"Fixing a fireplace issue", blurb:"Electric fireplaces. If a flame effect looks wrong, she already knows why." },
  { id:"debbie", model:"debbie", name:"Debbie", role:"Heat products", side:-1, z:0.8, personality:"Keeps every room in the catalog warm.", topics:"Baseboards and Heat products", shirt:"#b83c4c", pants:"#2d3138", skin:"#e8c4a4", hair:"#211611", style:"straight", part:0.012, framing:true, eyeShape:"almond", earrings:"drop", alwaysSmile:true, sleeves:true, screen:"sheet",
    status:"Heat products", blurb:"Baseboards, wall heaters and everything that keeps a room warm in January." },
  { id:"olivia", model:"olivia", name:"Olivia", role:"Designer, web and channel images", side:-1, z:-1.05, personality:"Creates every image for the website and the other channels. Notices every pixel.", topics:"Retouching, lifestyle images, banners and social graphics", shirt:"#2a9d8f", pants:"#22262c", skin:"#f2d6c6", hair:"#6e5741", highlight:"#8a6f52", framing:true, style:"straight", part:-0.02, earrings:"small", alwaysSmile:true, coat:true, slim:0.9, sleeves:true, screen:"swatch",
    status:"Retouching product shots", blurb:"Turns product shots and brand colors into pages people actually want to scroll." },
  { id:"luis", name:"Luis", model:"luis", role:"Web Manager", side:-1, z:4.5, personality:"Headphones on, building the web.", topics:"The Dimplex, Convectair and Cadet sites", shirt:"#34495e", pants:"#23272e", skin:"#b98a68", hair:"#0c0c0e", style:"short", sleeves:false, screen:"code", headphones:true,
    status:"Headphones on, building the web", blurb:"Dimplex, Convectair and Cadet sites. Headphones on means deep in a build." },
  { id:"carla", name:"Carla", model:"carla", role:"Events and tradeshows", side:-1, z:2.65, personality:"Friendly organiser. Runs every tradeshow, booth and event trip.", topics:"Tradeshows, booths and event logistics", shirt:"#e2ac2f", pants:"#2a2f3a", skin:"#e6b38c", hair:"#3a2418", style:"wavy", sleeves:true, screen:"tasks",
    status:"Planning the next show", blurb:"Ask her for anything and the answer is the same: on it." },
  /* visitors from other teams: no desk here, they walk in now and then, talk to someone and leave */
  { id:"nolan", model:"nolan", name:"Nolan", role:"Marketing Director", guest:true, freq:3, hosts:["erica","allyson"], side:1, z:0, personality:"Erica and Allyson's boss. Drops by to talk plans, events and priorities.", topics:"Plans, events and priorities", shirt:"#2f5d8a", pants:"#2b2f36", skin:"#e8bf9e", hair:"#4a3020", style:"short", sleeves:true,
    status:"Visiting the managers", blurb:"Comes down to catch up with Erica and Allyson on plans and events." },
  { id:"elena", model:"elena", name:"Elena", role:"Product Manager, Flame", guest:true, freq:3, hosts:["stephanie","luis"], side:1, z:0, personality:"Owns the fireplace lineup. Comes by to work with Stephanie and Luis.", topics:"Fireplace launches, specs and product pages", shirt:"#b0476b", pants:"#262a31", skin:"#d9a27c", hair:"#2b1a12", style:"wavy", sleeves:true, earrings:"small",
    status:"Visiting about fireplaces", blurb:"If a fireplace is launching, she was there first." },
  { id:"tessa", model:"tessa", name:"Tessa", role:"Product Manager, Heat", guest:true, freq:0.5, hosts:["erica","luis"], side:1, z:0, personality:"Owns the heating lineup. Comes by now and then to see Erica and Luis.", topics:"Heaters, baseboards and heat launches", shirt:"#3e8e6a", pants:"#2a2d35", skin:"#f2d2bf", hair:"#b5733f", style:"straight", sleeves:true,
    status:"Visiting about heat products", blurb:"Baseboards, wall heaters and everything in between." },
  { id:"grant", model:"grant", name:"Grant", role:"Operations, visiting", guest:true, freq:0.8, side:1, z:0, personality:"Calm, practical, always checking when things ship.", topics:"Shipping, stock and warehouses", shirt:"#6b6f76", pants:"#23272e", skin:"#c99673", hair:"#18120e", style:"short", sleeves:true, glasses:true,
    status:"Visiting the marketing floor", blurb:"If it ships, he knows when." },
  { id:"hana", model:"hana", name:"Hana", role:"Visiting the managers", guest:true, freq:1, hosts:["erica","allyson"], side:1, z:0, personality:"Friendly, precise, and somehow always has snacks.", topics:"Budgets, invoices and approvals", shirt:"#d9d4c7", pants:"#2c3038", skin:"#f0d0b4", hair:"#0f0d0c", style:"straight", sleeves:true, earrings:"small",
    status:"Visiting the marketing floor", blurb:"Brings snacks and a budget question, in that order." },
  { id:"itsam", model:"itsam", name:"Sam", role:"IT support, visiting", guest:true, freq:0, hosts:[], side:1, z:0, personality:"Calm and quick. Has fixed every laptop on this floor at least once.", topics:"Laptops, Wi-Fi and passwords", shirt:"#2f6f9e", pants:"#2a2d35", skin:"#d8a57e", hair:"#2a1d14", style:"short", sleeves:true,
    status:"Fixing a computer", blurb:"Turns it off and on again, and somehow that always works." }
];
var LINES = {
  erica:["Two meetings back to back again", "Can we move this to Thursday?", "Approved, go ahead", "Planning next year already", "Budget numbers look good", "Who's free for a quick call?", "Let's talk after lunch", "Great job on that, team", "Sending the update now", "Calendar is full today"],
  allyson:["On a call with Ireland in five", "Who has the latest deck?", "Agenda is in your inbox", "Thanks for the update, team", "Can we sync tomorrow?", "Back to back calls today", "Love how this turned out", "One more meeting, then lunch", "Notes from the call are up", "Let's plan the next quarter"],
  stephanie:["Another fireplace question from a dealer", "The new flame photos look so good", "Who has the Optimyst manual?", "Specs for the new insert came in", "Checking the flame colours again", "Sending the fireplace specs to Luis", "Dealer wants the 60 inch in stock", "Updating the fireplace FAQ", "That ember bed looks so real", "Two new fireplace tickets"],
  debbie:["Baseboard specs are updated", "Loading new products in Plytix", "Which wattage is this one?", "Convectair or Cadet, this one?", "New thermostat photos are in", "Price list for Cadet is ready", "Plytix is slow today", "Fixing the baseboard titles", "Sell sheet is almost done", "New Com-Pak specs came in"],
  olivia:["New lifestyle photos are ready", "Retouching the fireplace shots", "Exporting the banners now", "Crop it or keep it wide?", "The colours look so good on this one", "Holiday banner, version three lol", "Who has the new logo files?", "Resizing everything for social", "Photo shoot next week", "This light is perfect"],
  luis:["Pushing a fix to the site", "New product page is live", "Checking it on mobile", "Clearing the cache", "Updating the menu", "Fixing a broken link", "The page loads faster now", "Testing the new filter", "Deploying in five", "One more page and I'm done"],
  carla:["Booth is booked for the show", "Brochures go to print today", "Hotel is confirmed", "Who needs a badge for the show?", "Samples ship tomorrow", "Planning the booth layout", "Event calendar for next year is up", "Giveaways just arrived", "Who's coming to the next show?", "Packing list is done"],
  marissa:["Can you hear me okay?","You are on mute!","Hi everyone!","Let me share my screen","My internet is slow today","Sending it on Teams","Can you see my screen?","Be right back, the dog is barking"],
  stephanieb:["Love the new banners!","Can we try it with more white space?","Brand colors only, please","Sharing my screen with the new layouts","Font looks too small","Updated the social graphics","Holiday banner is ready","New layout coming your way"],
  nolan:["A dealer called about the Ignite again","Do we have stock of the Revillusion?","Big order came in","Dealer meeting at 2"], elena:["Customers keep asking for the manual","Another call about the Optimyst water","Warranty question again","Phones are busy today"],
  tessa:["Specs for the new unit are almost final","Launch date might move","Testing the new heater","Prototype looks good"], grant:["Truck comes Thursday","Stock is looking good","Pallets are in","Warehouse is full"], hana:["Approved, you're welcome","Signed and sent","Quick question for you","Invoice is done"], itsam:["Have you tried restarting it?","Ticket closed","Updating your laptop tonight","Password reset, done"]
};
var REMOTE = [
  { id:"marissa", model:"marissa", name:"Marissa", fullName:"Marissa", role:"Designer, remote", remote:true, sx:-1.95, shirt:"#4f7cc4", pants:"#2a2d35", skin:"#e9b996", hair:"#5a3a26", style:"wavy", sleeves:true, glasses:true,
    status:"Online, working remotely", personality:"Works remotely and is always one message away.", topics:"Team updates and shared files" },
  { id:"stephanieb", name:"Stephanie B.", model:"stephanieb", fullName:"Stephanie Benoit", role:"Designer, remote", remote:true, sx:1.95, shirt:"#151618", dot:"#b5543a", pants:"#2b2f36", skin:"#f1d3c2", hair:"#7a3b22", highlight:"#a5583a", style:"curly", sleeves:false, sleeveless:true, lips:"#b3122a", earrings:true, alwaysSmile:true,
    status:"Working on new designs", personality:"Designer on the team, works remotely. Notices every detail of the brand look.", topics:"Banners, layouts, social graphics and the brand look" }
];
/* this week only (Luis, 24 Nov): Marissa works from the office too, at a desk in the back left corner, with the same
   rules as everyone. From Saturday Nov 28 she is back on her wall TV on her own. ?marissa=in forces it for a check. */
/* 27 Nov (Luis): the office week is over, Marissa is back on her wall TV. ?marissa=in still shows the desk for a check. */
var MARISSA_IN = /[?&]marissa=in/.test(location.search || "");
if (MARISSA_IN) {
  var MQ = REMOTE.shift();
  delete MQ.remote; delete MQ.sx;
  MQ.side = -1; MQ.z = -2.9; MQ.role = "Designer"; MQ.screen = "swatch";
  MQ.status = "Working on team updates"; MQ.personality = "Designer on the team. Organised, friendly and always on top of the shared files.";
  MQ.topics = "Team updates, shared files and design work"; MQ.blurb = "Keeps the shared folders tidy and the team in the loop. This week, from the desk in the corner.";
  PEOPLE.push(MQ);
  LINES.marissa = ["Who has the latest version of the file?", "I just updated the shared folder", "Nice to be in the office this week!", "Coffee, anyone?"];
}
var ALL = PEOPLE.concat(REMOTE);
var BY = {}; ALL.forEach(function(p, i){ BY[p.id] = p; p.idx = i; });


/* ---------- renderer ---------- */
var renderer;
try {
  renderer = new T.WebGLRenderer({ antialias:true, powerPreference:"high-performance" });
} catch (e) { fail("The 3D office needs WebGL. Try a recent version of Chrome, Edge, Safari or Firefox."); return; }
var isSmall = Math.min(window.innerWidth, window.innerHeight) < 700;
/* phones and small tablets: the scanned people's textures are halved (1024 to 512), or the page needs about 280 MB of
   graphics memory and mobile browsers kill the tab before the office shows */
var LOWMEM = isSmall || (window.matchMedia && matchMedia("(pointer: coarse)").matches) || (navigator.deviceMemory > 0 && navigator.deviceMemory <= 4) || /[?&]lowmem/.test(location.search);
/* if the browser drops the 3D context anyway, say so instead of leaving a frozen or blank page */
renderer.domElement.addEventListener("webglcontextlost", function(e){ e.preventDefault(); fail("The office ran out of graphics memory on this device. Close other tabs and reload the page."); }, false);
renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 1.5));
renderer.shadowMap.enabled = true;
renderer.shadowMap.type = T.PCFShadowMap;
renderer.shadowMap.autoUpdate = false;
renderer.outputColorSpace = T.SRGBColorSpace;
renderer.toneMapping = T.ACESFilmicToneMapping;
renderer.toneMappingExposure = 1.0;
renderer.useLegacyLights = true;
stage.insertBefore(renderer.domElement, stage.firstChild);
var canvas = renderer.domElement;
var maxAniso = renderer.capabilities.getMaxAnisotropy();

var scene = new T.Scene();
scene.background = new T.Color(0xe7ebee);
var camera = new T.OrthographicCamera(-10, 10, 10, -10, 0.1, 220);
var reduceMotion = window.matchMedia && window.matchMedia("(prefers-reduced-motion: reduce)").matches;
var pmrem = new T.PMREMGenerator(renderer);
scene.environment = pmrem.fromScene(new RoomEnvironment(renderer), 0.04).texture;
var composer = null, aoPass = null;

/* ---------- lights ---------- */
var hemiL = new T.HemisphereLight(0xffffff, 0xc9b49a, 0.42); scene.add(hemiL);
var sun = new T.DirectionalLight(0xfff4e6, 1.0);
sun.position.set(9, 20, 15.9);
sun.target.position.set(0, 0, 1.9);
sun.castShadow = true;
sun.shadow.mapSize.set(isSmall ? 1024 : 2048, isSmall ? 1024 : 2048);
var sc = sun.shadow.camera;
sc.left = -7.5; sc.right = 7.5; sc.top = 7.5; sc.bottom = -7.5; sc.near = 5; sc.far = 50;
sun.shadow.bias = -0.0004;
sun.shadow.normalBias = 0.03;
sun.shadow.radius = 3;
scene.add(sun, sun.target);
var fill = new T.DirectionalLight(0xdce7ff, 0.28);
fill.position.set(-12, 9, -2);
scene.add(fill);

/* ---------- helpers ---------- */
var V3 = T.Vector3;
function lerp(a,b,k){ return a + (b - a) * k; }
function clamp(v,a,b){ return Math.max(a, Math.min(b, v)); }
function ease(k){ k = clamp(k,0,1); return k * k * (3 - 2 * k); }
function bump(u, a, b, f){ return ease((u - a) / f) * (1 - ease((u - b) / f)); }
function seeded(s){ return function(){ s = (s * 16807) % 2147483647; return s / 2147483647; }; }
function noise(t){ return Math.sin(t) * 0.5 + Math.sin(t * 2.31 + 1.3) * 0.3 + Math.sin(t * 5.17 + 0.7) * 0.2; }

var G = {
  box: new T.BoxGeometry(1,1,1),
  sph: new T.SphereGeometry(1, 24, 16),
  lowSph: new T.SphereGeometry(1, 10, 8),
  cyl: new T.CylinderGeometry(1,1,1,20),
  limb: new T.CylinderGeometry(1,1,1,14).translate(0,-0.5,0),
  plane: new T.PlaneGeometry(1,1),
  hcap: new T.SphereGeometry(1, 24, 14, 0, Math.PI * 2, 0, Math.PI * 0.52),
  smile: new T.TorusGeometry(0.028, 0.0055, 6, 14, Math.PI),
  band: new T.TorusGeometry(0.152, 0.017, 8, 28, Math.PI),
  ring: new T.TorusGeometry(1, 0.12, 8, 24),
  torso: new T.LatheGeometry([[0,0],[0.165,0],[0.182,0.08],[0.178,0.25],[0.198,0.44],[0.208,0.52],[0.17,0.6],[0.08,0.635],[0,0.64]].map(function(p){ return new T.Vector2(p[0], p[1]); }), 24),
  flame: new T.LatheGeometry([[0,0],[0.05,0.025],[0.062,0.075],[0.048,0.15],[0.024,0.22],[0,0.27]].map(function(p){ return new T.Vector2(p[0], p[1]); }), 12)
};
var matCache = {};
function M(color, o){
  var key = color + JSON.stringify(o || {});
  if (!matCache[key]) matCache[key] = new T.MeshStandardMaterial(Object.assign({ color:color, roughness:0.7, metalness:0 }, o || {}));
  return matCache[key];
}
function add(geo, mat, sx, sy, sz, x, y, z, parent, shadow){
  var m = new T.Mesh(geo, mat);
  m.scale.set(sx, sy, sz);
  m.position.set(x, y, z);
  m.castShadow = shadow !== false && Math.abs(sx * sy * sz) > 0.004;
  m.receiveShadow = true;
  parent.add(m);
  return m;
}
/* a Dimplex catalogue cover: a lit fireplace in a living room, the logo and the year (v: two different covers) */
function catalogCover(v){
  return canvasTex(256, 340, function(g, w, h){
    /* the room: warm wall, wood floor */
    var bg = g.createLinearGradient(0, 0, 0, h); bg.addColorStop(0, v ? "#3b3a40" : "#e9e2d6"); bg.addColorStop(1, v ? "#26252a" : "#cfc4b2");
    g.fillStyle = bg; g.fillRect(0, 0, w, h);
    g.fillStyle = v ? "#5b4636" : "#a98563"; g.fillRect(0, h * 0.72, w, h * 0.28);
    /* the fireplace: a dark firebox in a stone or white surround, flames inside */
    var fx = w * 0.16, fy = h * 0.36, fw = w * 0.68, fh = h * 0.34;
    g.fillStyle = v ? "#d9d4cc" : "#f6f4ef"; g.fillRect(fx - 12, fy - 14, fw + 24, fh + 26);
    g.fillStyle = "#121214"; g.fillRect(fx, fy, fw, fh);
    for (var i = 0; i < 9; i++) {
      var x = fx + 10 + i * (fw - 20) / 8, fl = g.createLinearGradient(0, fy + fh, 0, fy + fh * 0.25);
      fl.addColorStop(0, "#ffd36b"); fl.addColorStop(0.45, "#ff8a1f"); fl.addColorStop(1, "rgba(220,60,20,0)");
      g.fillStyle = fl; g.beginPath(); g.moveTo(x - 10, fy + fh - 6); g.quadraticCurveTo(x - 6, fy + fh * (0.45 + 0.1 * ((i * 7) % 3)), x, fy + fh * (0.22 + 0.08 * (i % 3)));
      g.quadraticCurveTo(x + 6, fy + fh * 0.5, x + 10, fy + fh - 6); g.closePath(); g.fill();
    }
    g.fillStyle = "rgba(255,170,60,0.18)"; g.fillRect(fx - 12, fy + fh + 12, fw + 24, 26);
    /* the brand bar and the title */
    g.fillStyle = "#d7324f"; g.fillRect(0, 0, w, 58);
    g.fillStyle = "#ffffff"; g.font = "bold 34px Arial, sans-serif"; g.textAlign = "center"; g.fillText("Dimplex", w / 2, 42);
    g.fillStyle = v ? "#ffffff" : "#1a1a1a"; g.font = "bold 22px Arial, sans-serif"; g.fillText(v ? "Fireplaces 2026" : "Product Catalogue", w / 2, 96);
    g.font = "15px Arial, sans-serif"; g.fillText(v ? "Electric fireplaces and inserts" : "2026 Edition", w / 2, 120);
  });
}
function canvasTex(w, h, draw){
  var c = document.createElement("canvas");
  c.width = w; c.height = h;
  var g = c.getContext("2d");
  draw(g, w, h);
  var t = new T.CanvasTexture(c);
  t.colorSpace = T.SRGBColorSpace;
  t.anisotropy = maxAniso;
  return t;
}
function rrect(g, x, y, w, h, r){
  g.beginPath(); g.moveTo(x + r, y); g.arcTo(x + w, y, x + w, y + h, r); g.arcTo(x + w, y + h, x, y + h, r);
  g.arcTo(x, y + h, x, y, r); g.arcTo(x, y, x + w, y, r); g.closePath();
}
var FONT = '"Helvetica Neue", Arial, sans-serif';

/* ---------- materials ---------- */
var wallMat = M("#f3f3f0", { roughness:0.93 });
var metalDark = M("#2a2e35", { roughness:0.35, metalness:0.6 });
var alu = M("#a9b0b8", { roughness:0.3, metalness:0.75 });
var deskTop = M("#f6f5f1", { roughness:0.45 });
var oakMat = M("#c79d6e", { roughness:0.55 });
var fabric = M("#3a3f47", { roughness:0.9 });
var glassMat = new T.MeshStandardMaterial({ color:0xbfdbe6, roughness:0.05, metalness:0.2, transparent:true, opacity:0.22, depthWrite:false });
var eyeMat = M("#1b1d22", { roughness:0.3 });

/* ---------- floor ---------- */
/* Hallway: inner walls at x = +-4.5, entrance open at z = +6, Dimplex wall at z = -9. Compact desk rows against both side walls. */
/* the office carpet: grey carpet tiles with fine woven stripes, every tile turned a quarter from its neighbours
   (the classic checkerboard laying), 50 cm tiles */
var carpetTex = canvasTex(512, 512, function(g, w, h){
  var r = seeded(19), ts = 256;
  for (var ty = 0; ty < 2; ty++) for (var tx = 0; tx < 2; tx++) {
    var x0 = tx * ts, y0 = ty * ts, vert = (tx + ty) % 2 === 0;
    g.fillStyle = "#6e7277"; g.fillRect(x0, y0, ts, ts);
    /* fine stripes: alternating darker and lighter rows of loops */
    for (var k = 0; k < ts; k += 4) {
      var c = k % 8 === 0 ? "rgba(52,55,60,0.6)" : "rgba(160,164,168,0.3)";
      g.fillStyle = c;
      if (vert) g.fillRect(x0 + k, y0, 2, ts); else g.fillRect(x0, y0 + k, ts, 2);
    }
    /* a wider band every few stripes, like the weave in the photo */
    for (k = 10; k < ts; k += 36) {
      g.fillStyle = "rgba(60,64,70,0.28)";
      if (vert) g.fillRect(x0 + k, y0, 6, ts); else g.fillRect(x0, y0 + k, ts, 6);
    }
    /* loop texture: tiny speckles */
    for (k = 0; k < 2600; k++) { g.fillStyle = r() < 0.5 ? "rgba(40,42,46,0.18)" : "rgba(210,212,215,0.16)"; g.fillRect(x0 + r() * ts, y0 + r() * ts, 1.5, 1.5); }
    /* faint seam between tiles */
    g.fillStyle = "rgba(50,52,56,0.35)"; g.fillRect(x0, y0, ts, 1.5); g.fillRect(x0, y0, 1.5, ts);
  }
});
carpetTex.wrapS = carpetTex.wrapT = T.RepeatWrapping;
carpetTex.repeat.set(5.8, 10.2);
var floor = new T.Mesh(new T.PlaneGeometry(5.8, 10.2), new T.MeshStandardMaterial({ map:carpetTex, roughness:0.96, metalness:0, envMapIntensity:0.6 }));
floor.rotation.x = -Math.PI / 2;
floor.position.set(0, 0, 0.9);
floor.receiveShadow = true;
scene.add(floor);
add(G.box, M("#d4d8dd", { roughness:0.9 }), 6.2, 0.3, 10.6, 0, -0.151, 0.9, scene, false);

/* entrance mat */
add(G.box, M("#3a3f47", { roughness:1 }), 1.8, 0.016, 0.9, 0, 0.008, 5.4, scene, false);

/* ---------- walls ---------- */
/* left wall (full height, faces the camera). The hallway is a dead end at the logo wall. */
add(G.box, wallMat, 0.2, 3.2, 10.4, -2.9, 1.6, 0.9, scene);
/* right wall cut away to a low wall so the right row stays visible */
add(G.box, wallMat, 0.2, 0.8, 10.4, 2.9, 0.4, 0.9, scene);
add(G.box, M("#e2e2dc", { roughness:0.8 }), 0.26, 0.04, 10.4, 2.9, 0.82, 0.9, scene, false);
add(G.box, wallMat, 5.8, 3.2, 0.2, 0, 1.6, -4.2, scene);
var skirt = M("#dcdcd6", { roughness:0.8 });
add(G.box, skirt, 0.03, 0.1, 10.2, -2.79, 0.05, 0.9, scene, false);
add(G.box, skirt, 5.6, 0.1, 0.03, 0, 0.05, -4.09, scene, false);

/* high windows on the left wall, above the monitors */
var skyTex = canvasTex(256, 256, function(g, w, h){
  var gr = g.createLinearGradient(0, 0, 0, h);
  gr.addColorStop(0, "#b9d7ee"); gr.addColorStop(0.7, "#e4f0f8"); gr.addColorStop(1, "#f4f2ea");
  g.fillStyle = gr; g.fillRect(0, 0, w, h);
  var r = seeded(5);
  for (var i = 0; i < 9; i++) {
    var bw = 18 + r() * 34, bh = 30 + r() * 80, bx = r() * w;
    g.fillStyle = "rgba(150,170,190," + (0.25 + r() * 0.25).toFixed(2) + ")";
    g.fillRect(bx, h - bh, bw, bh);
  }
});
var winMat = new T.MeshBasicMaterial({ map:skyTex });
/* ---------- real weather outside the windows ----------
   The windows follow the actual weather in Cambridge, Ontario (Open-Meteo, free, no key), refreshed every 15 minutes:
   clear, cloudy, rain or snow, and dark when the sun is down. ?wx=snow|rain|cloud|clear forces one, for checking. */
var WX = { kind:"clear", temp:null, isDay:null, text:"", at:0, rain:[] };
var WX_FORCE = (/[?&]wx=(snow|rain|cloud|clear)\b/.exec(location.search || "") || [])[1];
function wxKind(code){
  if (code >= 71 && code <= 77 || code === 85 || code === 86) return "snow";
  if (code >= 51 && code <= 67 || code >= 80 && code <= 82 || code >= 95) return "rain";
  if (code >= 2) return "cloud";
  return "clear";
}
var WX_TEXT = { snow:"Snow", rain:"Rain", cloud:"Cloudy", clear:"Clear" };
/* the people react to the weather hour by hour (SIMWX): the day's hourly record, read once when the page opens
   and then kept, so the director gets the same input on every screen whatever the time the page was opened */
var SIMWX = null;
function simWx(T){
  var h = Math.floor(T / 3600), H = SIMWX;
  /* the same hour gives the same answer: keep the last one (it is read many times a second) */
  if (simWx.h === h && simWx.H === H && simWx.o) return simWx.o;
  var c = H && H.code[h], tp = H && H.temp[h];
  simWx.h = h; simWx.H = H;
  return simWx.o = { kind:WX_FORCE || (c === undefined || c === null ? "clear" : wxKind(c)), temp:tp === undefined || tp === null ? null : Math.round(tp), isDay:H && H.day[h] !== undefined && H.day[h] !== null ? H.day[h] === 1 : null };
}
function wxFetch(){
  return fetch("https://api.open-meteo.com/v1/forecast?latitude=43.36&longitude=-80.31&current=temperature_2m,weather_code,is_day&hourly=temperature_2m,weather_code,is_day&daily=weather_code&past_days=14&forecast_days=1&timezone=America%2FToronto")
    .then(function(r){ return r.json(); })
    .then(function(j){
      var hr = j && j.hourly;
      if (hr && hr.time && !SIMWX) {
        var tz = torontoAt(WORLD_NOW()), pre = tz.y + "-" + ("0" + tz.mo).slice(-2) + "-" + ("0" + tz.d).slice(-2) + "T", H = { code:[], temp:[], day:[] };
        hr.time.forEach(function(ts, i){ if (ts.indexOf(pre) === 0) { var hh = +ts.slice(11, 13); H.code[hh] = hr.weather_code[i]; H.temp[hh] = hr.temperature_2m[i]; H.day[hh] = hr.is_day ? hr.is_day[i] : null; } });
        if (H.code.length) {
          SIMWX = H;
          /* it came after the world was built without it (slow network): build it again, so this screen ends up in
             the same world as the screens that had the record from the start */
          if (SIM.loadMs !== undefined) { resetWorld(); simTo(WT()); }
        }
      }
      var c = j && j.current; if (!c) return;
      WX.kind = wxKind(c.weather_code); WX.temp = Math.round(c.temperature_2m); WX.isDay = c.is_day === 1;
      /* the days it snowed (Toronto dates), for the snow piling up on the sills */
      var dl = j.daily; WX.snowDays = [];
      if (dl && dl.time && dl.weather_code) dl.time.forEach(function(ds, i){ var a = /^(\d+)-(\d+)-(\d+)$/.exec(ds); if (a && wxKind(dl.weather_code[i]) === "snow") WX.snowDays.push((+a[1]) * 1000 + (+a[2] - 1) * 40 + (+a[3])); });
    }).catch(function(){});
}
var WX_FIRST = wxFetch(); setInterval(wxFetch, 15 * 60 * 1000);
/* what is going on in the world (shows, movies, celebrities, music, weird news): up to 32 stories a day (one chat
   each), written every morning by the GitHub Action in tools/world-news.mjs into world-news.json.
   Four news chats an hour: slot k opens at 9:00 + k * 15 min (32 slots, to 16:45), one story per slot (if a day has
   fewer stories, their extra chats, when there are any, fill the rest). Each chat is told once, and the five tellers take equal turns */
/* 3 Dec (Luis): the news has to be talked about a lot. One news chat every 5 minutes (up to 96 a day: 32 stories with 3 chats each).
   10 Dec (Luis): keep that schedule, but never let stories pile up (he saw 5 in a row in 3 minutes). A slot lives 4 minutes;
   if nobody told it by then it is dropped, so at most one story is ever waiting */
var WNEWS = null, WNEWS_USED = {}, WNEWS_SLOT0 = 9 * 3600, WNEWS_GAP = 5 * 60, WNEWS_SLOTS = 96, WNEWS_LIFE = 4 * 60, WNEWS_END = 17 * 3600;
var WNEWS_TELLERS = ["carla", "erica", "olivia", "stephanie", "debbie"];
function wnewsToday(){
  if (!WNEWS || !SIM.day) return null;
  var d = SIM.day, k = d.y + "-" + ("0" + d.mo).slice(-2) + "-" + ("0" + d.d).slice(-2);
  if (WNEWS.date === k) return WNEWS.items;
  /* 9 Dec: if today's run is late, the previous workday's news fills in (up to 3 days old, covers a weekend) instead of a silent office */
  var age = (Date.UTC(d.y, d.mo - 1, d.d) - Date.parse(WNEWS.date + "T00:00:00Z")) / 864e5;
  return age > 0 && age <= 3 ? WNEWS.items : null;
}
window.__wnews = function(){ return { file:WNEWS, today:wnewsToday(), told:Object.keys(WNEWS_USED) }; };
/* the chats that are open at world second t: each story's next untold chat, once its slot has come */
function wnewsDue(t){
  var W = wnewsToday(), out = [];
  if (!W || t >= WNEWS_END) return out;
  W.forEach(function(it, i){
    for (var j = 0; j < it.chats.length; j++) {
      if (WNEWS_USED[i + "_" + j]) continue;
      var k = j * W.length + i, open = WNEWS_SLOT0 + k * WNEWS_GAP;
      if (k < WNEWS_SLOTS && t >= open && t < open + WNEWS_LIFE) out.push({ wk:i + "_" + j, lines:it.chats[j].slice(0, 3), open:open, teller:WNEWS_TELLERS[k % WNEWS_TELLERS.length] });
      break;
    }
  });
  return out;
}
/* is a news chat waiting? (a desk visit then lasts long enough for its 3 lines) */
function wnewsPending(t){ return wnewsDue(t).length > 0; }
/* is it p's turn to tell one? Then p feels like talking to someone */
function wnewsMine(p, t){ return p.id !== "luis" && p.id !== "allyson" && !p.guest && wnewsDue(t).some(function(d){ return d.teller === p.id || t >= d.open + 120; }); }
var WNEWS_FIRST = fetch("world-news.json?d=" + Math.floor(Date.now() / 3600000), { cache:"no-store" })
  .then(function(r){ return r.ok ? r.json() : null; })
  .then(function(j){
    if (!j || !Array.isArray(j.items) || WNEWS) return;
    j.items = j.items.map(function(it){ if (it && !it.chats && Array.isArray(it.lines)) it.chats = [it.lines]; return it; })
      .filter(function(it){ return it && Array.isArray(it.chats) && it.chats.length && it.chats[0].length >= 2; }).slice(0, 32);
    WNEWS = j;
    /* it came after the world was built without it: build it again, same as the weather */
    if (SIM.loadMs !== undefined && wnewsToday()) { resetWorld(); simTo(WT()); }
  }).catch(function(){});
/* new version of the office: every 2 minutes ask the server whether the page changed (ETag / Last-Modified);
   when it did, reload as soon as nobody is looking (tab hidden) or the viewer has not touched anything for 2 minutes,
   so whoever has the office open since the morning gets the latest changes without refreshing by hand */
(function(){
  var base = null, pending = false, lastTouch = Date.now();
  ["pointerdown", "pointermove", "keydown", "wheel", "touchstart"].forEach(function(ev){ addEventListener(ev, function(){ lastTouch = Date.now(); }, { passive:true }); });
  function tag(r){ return r.headers.get("ETag") || r.headers.get("Last-Modified") || ""; }
  function check(){
    fetch(location.pathname, { method:"HEAD", cache:"no-store" }).then(function(r){
      var v = tag(r); if (!v || !r.ok) return;
      if (base === null) base = v; else if (v !== base) pending = true;
      maybe();
    }).catch(function(){});
  }
  function maybe(){ if (pending && (document.hidden || Date.now() - lastTouch > 120000)) location.reload(); }
  check(); setInterval(check, 120000); setInterval(maybe, 15000);
  document.addEventListener("visibilitychange", maybe);
})();
/* rain streaks past the windows (snow uses the falling flakes already there) */
(function(){
  var rt = canvasTex(128, 256, function(g, w, h){
    var r = seeded(57); g.strokeStyle = "rgba(210,225,240,0.75)"; g.lineWidth = 1.2;
    for (var i = 0; i < 60; i++) { var x = r() * w, y = r() * h, l = 10 + r() * 16; g.beginPath(); g.moveTo(x, y); g.lineTo(x - 2, y + l); g.stroke(); }
  });
  rt.wrapS = rt.wrapT = T.RepeatWrapping;
  [[4.5, 1.5], [-1.05, 1.5]].forEach(function(q, k){
    var tex = rt.clone(); tex.needsUpdate = true; tex.repeat.set(q[1] / 0.6, 1.0 / 0.6);
    var m = new T.Mesh(G.plane, new T.MeshBasicMaterial({ map:tex, transparent:true, depthWrite:false, toneMapped:false }));
    m.scale.set(q[1], 1.0, 1); m.position.set(-2.784, 2.15, q[0]); m.rotation.y = Math.PI / 2; m.renderOrder = 2; m.userData.dyn = true; m.visible = false; scene.add(m);
    WX.rain.push({ m:m, tex:tex, ph:k * 0.41 });
  });
})();
/* snow piles up on the window sills and against the glass, more with every snowy day in a row; ?snowdays=3 previews it */
var SNOWPILE = { days:0, at:-99, sills:[] };
(function(){
  var drift = canvasTex(256, 64, function(g, w, h){
    var gr = g.createLinearGradient(0, h, 0, 0); gr.addColorStop(0, "rgba(255,255,255,0.95)"); gr.addColorStop(0.55, "rgba(245,248,255,0.8)"); gr.addColorStop(1, "rgba(245,248,255,0)");
    g.fillStyle = gr; g.beginPath(); g.moveTo(0, h);
    for (var x = 0; x <= w; x += 8) g.lineTo(x, h * (0.25 + 0.3 * Math.sin(x * 0.045) * Math.sin(x * 0.013 + 1) + 0.25 * (Math.abs(x - w / 2) / (w / 2))));
    g.lineTo(w, h); g.closePath(); g.fill();
  });
  [[4.5, 1.5], [-1.05, 1.5]].forEach(function(q){
    var sill = add(G.box, M("#ffffff", { roughness:0.9 }), 0.07, 1, q[1], -2.76, 0, q[0], scene, false);
    var gl = new T.Mesh(G.plane, new T.MeshBasicMaterial({ map:drift, transparent:true, depthWrite:false, toneMapped:false }));
    gl.position.set(-2.786, 0, q[0]); gl.rotation.y = Math.PI / 2; gl.renderOrder = 3;
    sill.userData.dyn = gl.userData.dyn = true; sill.visible = gl.visible = false; scene.add(gl);
    SNOWPILE.sills.push({ sill:sill, glass:gl, w:q[1] });
  });
})();
function snowDaysNow(){
  var q = /[?&]snowdays=(\d+)/.exec(location.search || ""); if (q) return +q[1];
  /* past days come from the weather service (the same for every viewer); today counts while it is snowing now */
  var kind = WX_FORCE || WX.kind, today = dayKey(), log = (WX.snowDays || []).filter(function(k){ return k !== today; });
  if (kind === "snow") log.push(today);
  /* count back from today: days in a row it snowed; a warm day melts it */
  var n = 0, d = new Date(DAY.d || worldDate());
  for (var i = 0; i < 14; i++) {
    var k = d.getFullYear() * 1000 + d.getMonth() * 40 + d.getDate();
    if (log.indexOf(k) >= 0) n++; else if (i > 0) break;
    d.setDate(d.getDate() - 1);
  }
  if (WX.temp !== null && WX.temp > 4 && kind !== "snow") n = 0;
  return n;
}
function snowPileTick(t){
  if (t - SNOWPILE.at > 60 || SNOWPILE.at < 0) { SNOWPILE.at = t; SNOWPILE.days = snowDaysNow(); }
  var n = SNOWPILE.days, hS = n ? [0, 0.015, 0.03, 0.045][Math.min(3, n)] + 0.004 * Math.max(0, n - 3) : 0, hG = n ? [0, 0.06, 0.13, 0.22][Math.min(3, n)] + 0.02 * Math.max(0, n - 3) : 0;
  SNOWPILE.sills.forEach(function(s){
    s.sill.visible = s.glass.visible = n > 0;
    if (!n) return;
    s.sill.scale.y = hS; s.sill.position.y = 2.15 - 0.5 - 0.045 + hS / 2;
    s.glass.scale.set(s.w, Math.min(0.4, hG), 1); s.glass.position.y = 2.15 - 0.5 + Math.min(0.4, hG) / 2;
  });
}
function weatherTick(t){
  snowPileTick(t);
  var kind = WX_FORCE || WX.kind;
  var day = WX.isDay !== null ? WX.isDay : (DAY.h >= 7 && DAY.h < 17);
  /* window colour: daylight tinted by the clouds, deep blue at night */
  /* (linear colour values: 0.5 already reads as a mid grey) */
  var tint = kind === "clear" ? 1 : kind === "cloud" ? 0.6 : 0.42;
  var target = WX.col || (WX.col = new T.Color());
  if (day) target.setRGB(tint, tint, tint * 1.03); else target.setRGB(0.025, 0.035, 0.07);
  winMat.color.lerp(target, 0.03);
  WX.rain.forEach(function(r){ r.m.visible = kind === "rain"; if (r.m.visible) { r.tex.offset.y = (t * 0.9 + r.ph) % 1; r.tex.offset.x = (t * 0.05) % 1; } });
  seasonFx.snow.forEach(function(sn){ if (sn.m) sn.m.visible = kind === "snow"; });
  WX.text = (WX.temp !== null ? WX.temp + "\u00b0C " : "") + WX_TEXT[kind];
}
[[4.5, 1.5], [-1.05, 1.5]].forEach(function(q){
  var z = q[0], ww = q[1], wy = 2.15, wh = 1.0;
  var win = new T.Mesh(G.plane, winMat);
  win.scale.set(ww, wh, 1);
  win.position.set(-2.79, wy, z);
  win.rotation.y = Math.PI / 2;
  scene.add(win);
  add(G.box, alu, 0.06, 0.05, ww + 0.1, -2.77, wy - wh / 2 - 0.02, z, scene, false);
  add(G.box, alu, 0.06, 0.05, ww + 0.1, -2.77, wy + wh / 2 + 0.02, z, scene, false);
  add(G.box, alu, 0.06, wh + 0.06, 0.05, -2.77, wy, z - ww / 2 - 0.02, scene, false);
  add(G.box, alu, 0.06, wh + 0.06, 0.05, -2.77, wy, z + ww / 2 + 0.02, scene, false);
});

/* ---------- back wall: backlit Dimplex panel ---------- */
add(G.box, M("#2c3138", { roughness:0.85 }), 5.6, 3.2, 0.06, 0, 1.6, -4.07, scene, false);
var haloTex = canvasTex(256, 128, function(g, w, h){
  var gr = g.createRadialGradient(w / 2, h / 2, 4, w / 2, h / 2, w / 2);
  gr.addColorStop(0, "rgba(255,255,255,0.75)"); gr.addColorStop(0.45, "rgba(255,236,236,0.28)"); gr.addColorStop(1, "rgba(255,255,255,0)");
  g.fillStyle = gr; g.fillRect(0, 0, w, h);
});
var halo = new T.Mesh(G.plane, new T.MeshBasicMaterial({ map:haloTex, transparent:true, blending:T.AdditiveBlending, depthWrite:false, toneMapped:false }));
halo.scale.set(3.0, 1.3, 1); halo.position.set(0, 2.05, -4.02);
scene.add(halo);
var logoTex = canvasTex(1024, 262, function(g, w, h){
  g.fillStyle = "#ffffff"; g.fillRect(0, 0, w, h);
  var size = 190;
  g.font = "italic 900 " + size + "px " + FONT;
  var mw = g.measureText("Dimplex").width;
  if (mw > w * 0.84) { size = Math.floor(size * (w * 0.84) / mw); g.font = "italic 900 " + size + "px " + FONT; }
  g.fillStyle = "#E31837";
  g.textAlign = "center"; g.textBaseline = "middle";
  g.fillText("Dimplex", w / 2, h / 2 + 6);
});
elecReg(add(G.box, new T.MeshBasicMaterial({ color:0xffffff, toneMapped:false }), 2.24, 0.66, 0.12, 0, 2.05, -4.0, scene, false).material, 0.3);
var logo = new T.Mesh(G.plane, new T.MeshBasicMaterial({ map:logoTex, toneMapped:false })); elecReg(logo.material, 0.3);
logo.scale.set(2.1, 0.536, 1); logo.position.set(0, 2.05, -3.935);
scene.add(logo);
var logoLight = new T.PointLight(0xfff0f0, 0.55, 9, 2);
logoLight.position.set(0, 1.9, -2.7);
scene.add(logoLight);

/* ---------- entrance (bottom): the hallway opens onto a cross corridor with grey carpet ---------- */
var carpetTex = canvasTex(1024, 128, function(g, w, h){
  var r = seeded(91);
  g.fillStyle = "#8d949b"; g.fillRect(0, 0, w, h);
  for (var i = 0; i < 2600; i++) { g.fillStyle = "rgba(" + (r() < 0.5 ? "255,255,255," : "30,34,40,") + (0.04 + r() * 0.07).toFixed(3) + ")"; g.fillRect(r() * w, r() * h, 2, 2); }
  g.globalCompositeOperation = "destination-in";
  var fade = g.createLinearGradient(0, 0, w, 0);
  fade.addColorStop(0, "rgba(0,0,0,0)"); fade.addColorStop(0.18, "rgba(0,0,0,1)"); fade.addColorStop(0.82, "rgba(0,0,0,1)"); fade.addColorStop(1, "rgba(0,0,0,0)");
  g.fillStyle = fade; g.fillRect(0, 0, w, h);
});
var corridor = new T.Mesh(G.plane, new T.MeshStandardMaterial({ map:carpetTex, roughness:0.98, transparent:true, depthWrite:false }));
corridor.rotation.x = -Math.PI / 2; corridor.scale.set(15, 2.0, 1); corridor.position.set(0, 0.004, 7.0);
corridor.receiveShadow = true; scene.add(corridor);
var signTex = canvasTex(512, 160, function(g, w, h){
  g.fillStyle = "rgba(43,48,56,0.9)"; rrect(g, 0, 0, w, h, 22); g.fill();
  g.fillStyle = "#ffffff"; g.font = "700 46px " + FONT; g.textAlign = "left"; g.textBaseline = "middle";
  g.fillText("To meeting rooms", 34, h / 2 + 2);
  g.strokeStyle = "#ffffff"; g.lineWidth = 10; g.lineCap = "round"; g.lineJoin = "round";
  g.beginPath(); g.moveTo(420, 80); g.lineTo(486, 80); g.moveTo(458, 52); g.lineTo(488, 80); g.lineTo(458, 108); g.stroke();
});
var floorSign = new T.Mesh(G.plane, new T.MeshBasicMaterial({ map:signTex, transparent:true, toneMapped:false, depthWrite:false }));
floorSign.rotation.x = -Math.PI / 2; floorSign.scale.set(1.5, 0.47, 1); floorSign.position.set(1.7, 0.012, 7.0);
floorSign.renderOrder = 2; /* (the meeting rooms sign is gone: the printers live across the corridor now) */
var roomLampMat = new T.MeshBasicMaterial({ color:0x29c46b, toneMapped:false });
var lampDot = new T.Mesh(new T.CircleGeometry(0.05, 20), roomLampMat);
lampDot.rotation.x = -Math.PI / 2; lampDot.position.set(0.82, 0.016, 7.0);

/* ---------- screens ---------- */
function screenTex(kind){
  return canvasTex(512, 320, function(g, w, h){
    var r = seeded(kind.length * 97 + 13), i, j;
    if (kind === "off") {
      var og = g.createLinearGradient(0, 0, w, h);
      og.addColorStop(0, "#1d2127"); og.addColorStop(0.5, "#14171b"); og.addColorStop(1, "#0f1114");
      g.fillStyle = og; g.fillRect(0, 0, w, h);
      g.fillStyle = "rgba(255,255,255,0.05)"; g.beginPath(); g.moveTo(0, 0); g.lineTo(w * 0.45, 0); g.lineTo(w * 0.2, h); g.lineTo(0, h); g.fill();
      return;
    }
    if (kind === "code") {
      g.fillStyle = "#1c2128"; g.fillRect(0, 0, w, h);
      g.fillStyle = "#242a32"; g.fillRect(0, 0, 96, h);
      g.fillStyle = "#14181d"; g.fillRect(0, 0, w, 24);
      ["#ff5f57","#febc2e","#28c840"].forEach(function(c, k){ g.fillStyle = c; g.beginPath(); g.arc(14 + k * 16, 12, 5, 0, 7); g.fill(); });
      for (i = 0; i < 16; i++) { g.fillStyle = i === 3 ? "#3a6ea5" : "#3a424d"; g.fillRect(12, 36 + i * 16, 40 + r() * 36, 7); }
      var cols = ["#7fb3ff","#ff8fa3","#ffd479","#9be59b","#c9a7ff","#8a96a3","#8a96a3"];
      var y = 38;
      while (y < h - 8) {
        var x = 110 + Math.floor(r() * 4) * 16, n = 1 + Math.floor(r() * 4);
        for (j = 0; j < n; j++) { var ww = 18 + r() * 74; g.fillStyle = cols[Math.floor(r() * cols.length)]; g.fillRect(x, y, ww, 7); x += ww + 8; }
        y += 15;
      }
    } else if (kind === "web") {
      g.fillStyle = "#ffffff"; g.fillRect(0, 0, w, h);
      g.fillStyle = "#E31837"; g.font = "italic 900 24px " + FONT; g.textBaseline = "middle"; g.fillText("Dimplex", 18, 22);
      g.fillStyle = "#c9ced4"; for (i = 0; i < 5; i++) g.fillRect(230 + i * 52, 18, 38, 7);
      var gr = g.createLinearGradient(0, 44, 0, 170);
      gr.addColorStop(0, "#2a1d16"); gr.addColorStop(1, "#4b2a17");
      g.fillStyle = gr; g.fillRect(0, 44, w, 130);
      for (i = 0; i < 9; i++) { g.fillStyle = i % 2 ? "rgba(255,170,60,0.85)" : "rgba(255,110,30,0.8)"; g.beginPath(); var fx = 250 + i * 26; g.moveTo(fx - 14, 160); g.quadraticCurveTo(fx, 80 + r() * 30, fx + 14, 160); g.fill(); }
      g.fillStyle = "#ffffff"; g.fillRect(24, 80, 170, 14); g.fillRect(24, 102, 120, 9);
      g.fillStyle = "#E31837"; rrect(g, 24, 124, 86, 24, 5); g.fill();
      for (i = 0; i < 4; i++) { g.fillStyle = "#eef0f2"; g.fillRect(16 + i * 124, 190, 110, 82); g.fillStyle = "#c3c9cf"; g.fillRect(16 + i * 124, 282, 80, 7); g.fillRect(16 + i * 124, 296, 54, 7); }
    } else if (kind === "swatch") {
      g.fillStyle = "#2b2b31"; g.fillRect(0, 0, w, h);
      g.fillStyle = "#35353c"; g.fillRect(0, 0, 70, h); g.fillRect(w - 90, 0, 90, h);
      for (i = 0; i < 9; i++) { g.fillStyle = "#4b4b55"; g.fillRect(12, 20 + i * 26, 46, 12); }
      g.fillStyle = "#ffffff"; g.fillRect(90, 24, 312, 272);
      var pal = ["#E31837","#ff8a3d","#ffd166","#2fb3a3","#3b6fd8","#7a4fd0","#1d1d22","#f2e8dc"];
      for (i = 0; i < 4; i++) { g.fillStyle = pal[i]; g.fillRect(108 + i * 72, 44, 62, 92); }
      for (i = 0; i < 8; i++) { g.fillStyle = pal[i]; g.beginPath(); g.arc(128 + (i % 4) * 72, 170 + Math.floor(i / 4) * 54, 20, 0, 7); g.fill(); }
      g.fillStyle = "#e3e5e8"; g.fillRect(108, 244, 274, 10); g.fillRect(108, 262, 180, 10);
      for (i = 0; i < 8; i++) { g.fillStyle = pal[i]; g.fillRect(w - 76, 22 + i * 30, 18, 18); g.fillStyle = "#5c5c66"; g.fillRect(w - 52, 28 + i * 30, 40, 6); }
    } else if (kind === "cal" || kind === "cal2") {
      g.fillStyle = "#ffffff"; g.fillRect(0, 0, w, h);
      g.fillStyle = "#f2f4f7"; g.fillRect(0, 0, w, 40);
      g.fillStyle = "#2b3440"; g.font = "700 15px " + FONT; g.textBaseline = "middle";
      ["Mon","Tue","Wed","Thu","Fri"].forEach(function(d, k){ g.fillText(d, 56 + k * 92, 21); });
      g.strokeStyle = "#e3e7eb"; g.lineWidth = 1;
      for (i = 0; i < 10; i++) { g.beginPath(); g.moveTo(40, 44 + i * 28); g.lineTo(w, 44 + i * 28); g.stroke(); }
      var palc = kind === "cal" ? ["#3b6fd8","#5b8ee6","#7a4fd0","#E31837"] : ["#7a4fd0","#9b74e0","#3b6fd8","#E31837"];
      for (i = 0; i < 5; i++) {
        var yy = 46;
        while (yy < h - 10) {
          var bh = 24 + Math.floor(r() * 3) * 28;
          if (r() < 0.9) { g.fillStyle = palc[Math.floor(r() * palc.length)]; rrect(g, 46 + i * 92, yy, 84, Math.min(bh, h - yy - 4) - 3, 5); g.fill(); g.fillStyle = "rgba(255,255,255,0.8)"; g.fillRect(54 + i * 92, yy + 8, 44 + r() * 20, 5); }
          yy += bh;
        }
      }
    } else if (kind === "sheet") {
      g.fillStyle = "#ffffff"; g.fillRect(0, 0, w, h);
      g.fillStyle = "#b83c4c"; g.fillRect(0, 0, w, 34);
      g.fillStyle = "#ffffff"; g.font = "700 15px " + FONT; g.textBaseline = "middle"; g.fillText("Baseboard + wall heaters", 14, 18);
      g.strokeStyle = "#e1e5e9";
      for (i = 0; i < 12; i++) { g.beginPath(); g.moveTo(0, 54 + i * 22); g.lineTo(w, 54 + i * 22); g.stroke(); }
      for (j = 0; j < 5; j++) { g.beginPath(); g.moveTo(120 + j * 80, 34); g.lineTo(120 + j * 80, h); g.stroke(); }
      for (i = 0; i < 12; i++) {
        g.fillStyle = "#8b95a0"; g.fillRect(10, 40 + i * 22, 70 + r() * 30, 6);
        for (j = 0; j < 4; j++) { g.fillStyle = j === 3 ? "#f08a3e" : "#c4cbd2"; g.fillRect(128 + j * 80, 40 + i * 22, 20 + r() * 44, 6); }
      }
    } else if (kind === "fire") {
      g.fillStyle = "#f4f6f8"; g.fillRect(0, 0, w, h);
      g.fillStyle = "#ffffff"; g.fillRect(0, 0, 150, h);
      for (i = 0; i < 7; i++) { g.fillStyle = i === 1 ? "#ffe3d2" : "#ffffff"; g.fillRect(6, 10 + i * 42, 138, 36); g.fillStyle = i === 1 ? "#e0703a" : "#c7ced5"; g.fillRect(14, 20 + i * 42, 90, 6); g.fillStyle = "#dde2e7"; g.fillRect(14, 32 + i * 42, 60, 5); }
      g.fillStyle = "#1a1412"; g.fillRect(170, 20, 320, 170);
      var fg = g.createLinearGradient(0, 180, 0, 70);
      fg.addColorStop(0, "#ff4d10"); fg.addColorStop(0.6, "#ffa23a"); fg.addColorStop(1, "rgba(255,210,120,0.1)");
      g.fillStyle = fg;
      for (i = 0; i < 8; i++) { var cx = 200 + i * 38; g.beginPath(); g.moveTo(cx - 16, 182); g.quadraticCurveTo(cx - 4, 90 + r() * 40, cx + 2, 70 + r() * 40); g.quadraticCurveTo(cx + 8, 120, cx + 18, 182); g.fill(); }
      g.fillStyle = "#c7ced5"; g.fillRect(170, 210, 260, 10); g.fillRect(170, 230, 200, 8); g.fillRect(170, 246, 230, 8);
      g.fillStyle = "#e0703a"; rrect(g, 170, 270, 110, 28, 6); g.fill();
    } else {
      g.fillStyle = "#ffffff"; g.fillRect(0, 0, w, h);
      g.fillStyle = "#2b3440"; g.font = "700 20px " + FONT; g.textBaseline = "middle"; g.fillText("Today", 22, 28);
      for (i = 0; i < 7; i++) {
        var done = i < 5;
        g.strokeStyle = done ? "#2fa36b" : "#b9c1c9"; g.lineWidth = 3;
        rrect(g, 22, 58 + i * 36, 22, 22, 5); g.stroke();
        if (done) { g.beginPath(); g.moveTo(27, 69 + i * 36); g.lineTo(32, 75 + i * 36); g.lineTo(40, 63 + i * 36); g.stroke(); }
        g.fillStyle = done ? "#a7b0b9" : "#3b4550"; g.fillRect(58, 65 + i * 36, 120 + r() * 200, 8);
      }
    }
  });
}

/* ---------- furniture ---------- */
var plane1 = G.plane;
G.hsph = new T.SphereGeometry(1, 32, 22);
G.hcap2 = new T.SphereGeometry(1, 32, 16, 0, Math.PI * 2, 0, Math.PI * 0.53);
G.band3 = new T.TorusGeometry(0.102, 0.011, 8, 32, Math.PI);
G.mouthArc = new T.TorusGeometry(0.017, 0.0032, 8, 24, Math.PI);
G.hoop = new T.TorusGeometry(0.019, 0.0026, 8, 28);
function monitor(parent, x, z, w, h, kind, ry){
  var g = new T.Group(); g.position.set(x, 0.76, z); g.rotation.y = ry || 0; parent.add(g);
  add(G.box, metalDark, 0.24, 0.015, 0.17, 0, 0.008, 0, g, false);
  add(G.box, metalDark, 0.045, 0.2 + h * 0.3, 0.03, 0, 0.1 + h * 0.15, -0.04, g);
  add(G.box, M("#1f2329", { roughness:0.4 }), w + 0.035, h + 0.035, 0.03, 0, 0.18 + h / 2, -0.02, g);
  var scr = new T.Mesh(plane1, new T.MeshBasicMaterial({ map:screenTex(kind), toneMapped:false }));
  scr.scale.set(w, h, 1); scr.position.set(0, 0.18 + h / 2, -0.003);
  scr.userData.dyn = true;
  g.add(scr);
  (parent.userData.screens = parent.userData.screens || []).push(scr);
  registerScreen(scr, kind, parent);
  return g;
}
/* ---------- screens come alive ----------
   Every desk screen does something while its owner works: code scrolls up and down on Luis's monitor and his second
   monitor is a chat that keeps getting replies, Olivia zooms in and out of a product photo, and everyone else scrolls
   and switches between tasks now and then. Screens freeze when their owner is away and go dark after hours. */
var LIVE_SCREENS = [];
/* ---------- world schedules for screens and small habits ----------
   Segment k of a schedule starts near k * P seconds of world time (shifted by up to J * P), and what happens in it
   comes from its own keyed random stream, so every screen shows the same thing at the same second without
   anything being stepped. wrng keys include the date. */
function gridStart(key, k, P, J){ return k * P + J * P * wrng(key, k)(); }
function gridAt(key, t, P, J){ var k = Math.floor(t / P); if (t < gridStart(key, k, P, J)) k--; return k; }
/* a quiet stretch inside each period of length P: [start, end) seconds of world time */
function gridGap(key, k, P, minL, maxL){ var r = wrng(key, k, 7), len = minL + (maxL - minL) * r(), s = k * P + (P - len) * r(); return [s, s + len]; }
function inGap(key, t, P, minL, maxL){ var g = gridGap(key, Math.floor(t / P), P, minL, maxL); return t >= g[0] && t < g[1]; }
/* the goal someone was on at world hour h (what their screen shows): the first one still due, among the ones they
   already had then */
function goalModeAt(p, h){
  if (!p || p.remote || p.guest) return null;
  var pl = planOf(p), best = null, first = true;
  pl.goals.slice().sort(function(a, b){ return a.due - b.due; }).forEach(function(g){
    if (best !== null || (g.at !== undefined && g.at > h) || g.due <= h) return;
    if (!first && g.due - h > 4) { best = ""; return; }
    first = false; best = g.label;
  });
  var L = best || "";
  if (!L) return null;
  if (/fireplace|flame|Optimyst/i.test(L)) return "flame";
  if (/page|site|menu|Convectair|Cadet/i.test(L)) return "cms";
  if (/sell sheet|copy|answer|specs|write/i.test(L)) return "doc";
  if (/dashboard|report|numbers|budget/i.test(L)) return "dash";
  if (/image|photo|banner|design/i.test(L)) return "design";
  if (/booth|event|show/i.test(L)) return "floor";
  if (/ticket/i.test(L)) return "ticket";
  return null;
}
function liveCanvas(w, h){ var c = document.createElement("canvas"); c.width = w; c.height = h; var t = new T.CanvasTexture(c); t.colorSpace = T.SRGBColorSpace; t.anisotropy = maxAniso; return { c:c, g:c.getContext("2d"), tex:t }; }
function codeSheet(){
  var L = liveCanvas(512, 1280), g = L.g, r = seeded(404), w = 512, h = 1280;
  g.fillStyle = "#1c2128"; g.fillRect(0, 0, w, h);
  g.fillStyle = "#242a32"; g.fillRect(0, 0, 96, h);
  for (var i = 0; i < 70; i++) { g.fillStyle = i % 9 === 3 ? "#3a6ea5" : "#3a424d"; g.fillRect(12, 18 + i * 18, 40 + r() * 36, 7); }
  var cols = ["#7fb3ff","#ff8fa3","#ffd479","#9be59b","#c9a7ff","#8a96a3","#8a96a3"], y = 14;
  while (y < h - 8) {
    var x = 110 + Math.floor(r() * 4) * 16, n = r() < 0.12 ? 0 : 1 + Math.floor(r() * 4);
    g.fillStyle = "#4a535e"; g.font = "10px monospace"; g.fillText(String(Math.round(y / 15) + 1), 100 - 22, y + 7);
    for (var j = 0; j < n; j++) { var ww = 18 + r() * 74; g.fillStyle = cols[Math.floor(r() * cols.length)]; g.fillRect(x, y, ww, 7); x += ww + 8; }
    y += 15;
  }
  L.tex.needsUpdate = true;
  L.tex.repeat.set(1, 320 / 1280); L.tex.offset.set(0, 1 - 320 / 1280);
  return L.tex;
}
/* a chat window: messages appear one after another, the newest at the bottom, with a typing indicator in between */
function chatScreen(n){
  var L = liveCanvas(512, 320);
  L.msgs = []; L.seg = null; L.typing = 0; L.key = "chat" + n;
  L.draw = function(){
    var g = L.g, w = 512, h = 320;
    g.fillStyle = "#1f1e1d"; g.fillRect(0, 0, w, h);
    g.fillStyle = "#2a2927"; g.fillRect(0, 0, w, 30);
    g.fillStyle = "#d97757"; g.beginPath(); g.arc(18, 15, 7, 0, 7); g.fill();
    g.fillStyle = "#e8e6e1"; g.font = "600 13px " + FONT; g.textBaseline = "middle"; g.fillText("Chat", 32, 15);
    g.fillStyle = "#2f2e2c"; rrect(g, 14, h - 40, w - 28, 28, 8); g.fill();
    g.fillStyle = "#6b6863"; g.fillRect(28, h - 29, 140, 6);
    var y = h - 52;
    if (L.typing) { g.fillStyle = "#8c8984"; for (var d = 0; d < 3; d++) { var a = 0.4 + 0.6 * Math.abs(Math.sin(performance.now() / 300 + d)); g.globalAlpha = a; g.beginPath(); g.arc(30 + d * 12, y, 4, 0, 7); g.fill(); } g.globalAlpha = 1; y -= 22; }
    for (var i = L.msgs.length - 1; i >= 0 && y > 40; i--) {
      var m = L.msgs[i], bh = 12 + m.lines * 11;
      y -= bh;
      if (m.me) { g.fillStyle = "#3b3a37"; rrect(g, w - 30 - m.w, y, m.w + 14, bh, 9); g.fill(); g.fillStyle = "#d8d5cf"; for (var k = 0; k < m.lines; k++) g.fillRect(w - 22 - m.w, y + 8 + k * 11, m.w * (k === m.lines - 1 ? 0.6 : 1) - 2, 5); }
      else { g.fillStyle = "#c9c5bd"; for (var k2 = 0; k2 < m.lines; k2++) g.fillRect(24, y + 6 + k2 * 11, m.w * (k2 === m.lines - 1 ? 0.55 : 1), 5); }
      y -= 10;
    }
    L.tex.needsUpdate = true;
  };
  /* one message every few seconds, mine then theirs (a world schedule: the same chat on every screen) */
  L.tick = function(t){
    var k = gridAt(L.key, t, 3.5, 0.5);
    if (k !== L.seg) {
      L.seg = k; L.msgs = [];
      for (var j = k - 13; j <= k; j++) { var r = wrng(L.key, j, 1); L.msgs.push((j & 1) === 0 ? { me:true, w:90 + r() * 170, lines:1 + Math.floor(r() * 2) } : { me:false, w:300 + r() * 120, lines:2 + Math.floor(r() * 5) }); }
      L.typing = (k & 1) === 0 ? 1 : 0;
    }
    L.draw();
  };
  L.tick(0);
  return L;
}
/* a photo editor: a lifestyle shot that the designer zooms into, pans across, and zooms back out of */
function photoScreen(){
  var P = document.createElement("canvas"); P.width = 640; P.height = 420; var p = P.getContext("2d"), r = seeded(77);
  var wall = p.createLinearGradient(0, 0, 0, 420); wall.addColorStop(0, "#d8cbb8"); wall.addColorStop(1, "#b9a68e"); p.fillStyle = wall; p.fillRect(0, 0, 640, 420);
  p.fillStyle = "#8a6a4e"; p.fillRect(0, 330, 640, 90);
  p.fillStyle = "#2b2a2e"; p.fillRect(200, 140, 240, 130); p.fillStyle = "#141416"; p.fillRect(212, 152, 216, 106);
  for (var i = 0; i < 10; i++) { p.fillStyle = i % 2 ? "rgba(255,170,60,0.9)" : "rgba(255,110,30,0.85)"; p.beginPath(); var fx = 225 + i * 20; p.moveTo(fx - 12, 252); p.quadraticCurveTo(fx, 170 + r() * 40, fx + 12, 252); p.fill(); }
  p.fillStyle = "#f2efe8"; p.fillRect(170, 270, 300, 14);
  p.fillStyle = "#6f7b6a"; p.fillRect(470, 250, 150, 90); p.fillStyle = "#5c6857"; p.fillRect(470, 230, 150, 30);
  p.fillStyle = "#3f6b3a"; p.beginPath(); p.arc(90, 260, 46, 0, 7); p.fill(); p.fillStyle = "#7a5636"; p.fillRect(76, 290, 28, 44);
  p.fillStyle = "#e9e3d6"; p.fillRect(250, 60, 140, 60); p.fillStyle = "#c7b79f"; p.fillRect(258, 68, 124, 44);
  /* Olivia's big monitor switches between real image work every half minute or so:
     zooming around the photo, spot healing, cropping for each channel, colour grading, building a banner,
     a before and after check and exporting. ?screen=retouch|crop|grade|banner|slider|export|zoom forces one */
  var L = liveCanvas(512, 320);
  L.z = 1; L.cx = 320; L.cy = 210; L.target = null; L.next = 0;
  var MODES = ["zoom", "retouch", "crop", "grade", "banner", "slider", "export"];
  var TOOL = { zoom:"Zoom", retouch:"Spot healing brush", crop:"Crop", grade:"Colour grading", banner:"Banner layout", slider:"Before / After", export:"Export" };
  var FILES = ["living-room--hero", "fireplace-wall--card", "media-console--hero", "bedroom-heater--card", "winter-campaign--banner"];
  L.mode = "zoom"; L.e = 0; L.mEnd = 0; L.file = FILES[0]; L.cr = null; L.hd = 0;
  L.spots = Array.from({ length:7 }, function(){ return { x:0.12 + r() * 0.76, y:0.18 + r() * 0.66 }; });
  var CROPS = [[16, 9, "16:9 Web hero"], [1, 1, "1:1 Instagram"], [4, 5, "4:5 Feed post"], [9, 16, "9:16 Story"]];
  var HEAD = ["Cozy up this winter", "Warmth, made beautiful", "The heart of the home"];
  L.draw = function(){
    var g = L.g, w = 512, h = 320, e = L.e, M = L.mode;
    g.fillStyle = "#2b2b31"; g.fillRect(0, 0, w, h);
    g.fillStyle = "#35353c"; g.fillRect(0, 0, 46, h); g.fillRect(w - 70, 0, 70, h); g.fillRect(0, 0, w, 20);
    var hot = { zoom:3, retouch:5, crop:1, grade:7, banner:6, slider:3, export:0 }[M];
    for (var i = 0; i < 9; i++) { g.fillStyle = i === hot ? "#5b7cfa" : "#4b4b55"; g.fillRect(10, 30 + i * 26, 26, 14); }
    var vx = 56, vy = 28, vw = w - 136, vh = h - 40, sw = 640 / L.z, sh = 420 / L.z;
    var sx = clamp(L.cx - sw / 2, 0, 640 - sw), sy = clamp(L.cy - sh / 2, 0, 420 - sh);
    g.drawImage(P, sx, sy, sw, sh, vx, vy, vw, vh);
    var flat = L.z < 1.05;
    g.fillStyle = "#c9c9d2"; g.font = "600 11px " + FONT; g.textBaseline = "middle";
    g.fillText(Math.round(L.z * 100) + "%   " + L.file + ".psd   ·   " + TOOL[M], 60, 11);
    /* right panel: layers by default, sliders while grading */
    if (M === "grade") {
      ["Temp", "Tint", "Expo", "Sat", "Vibr"].forEach(function(lb, j){
        var y = 40 + j * 42, kx = w - 60 + 50 * (0.5 + 0.38 * Math.sin(e * (0.5 + j * 0.17) + j));
        g.fillStyle = "#9a9aa6"; g.font = "600 9px " + FONT; g.fillText(lb, w - 60, y);
        g.fillStyle = "#4b4b55"; g.fillRect(w - 60, y + 12, 50, 3); g.fillStyle = "#e7e7ee"; g.beginPath(); g.arc(kx, y + 13.5, 4, 0, 7); g.fill();
      });
    } else {
      var nL = M === "banner" ? 2 + Math.min(4, Math.floor(e / 2.5)) : 6;
      for (i = 0; i < 6; i++) { g.fillStyle = i >= nL ? "#3a3a42" : (M === "banner" && i === nL - 1 ? "#5b7cfa" : "#4b4b55"); g.fillRect(w - 60, 30 + i * 34, 50, 22); }
    }
    if (M === "zoom") {
      g.strokeStyle = "rgba(255,255,255,0.7)"; g.setLineDash([5, 4]); g.strokeRect(vx + vw * 0.3, vy + vh * 0.3, vw * 0.4, vh * 0.4); g.setLineDash([]);
    } else if (M === "retouch" && flat) {
      var done = Math.min(L.spots.length, Math.floor(e / 2.2));
      L.spots.forEach(function(q, j){ if (j >= done) { g.fillStyle = "rgba(70,50,40,0.6)"; g.beginPath(); g.arc(vx + q.x * vw, vy + q.y * vh, 3.5, 0, 7); g.fill(); } });
      var A = L.spots[Math.max(0, done - 1)], B = L.spots[Math.min(done, L.spots.length - 1)], f = ease((e % 2.2) / 1.6);
      var cx = vx + lerp(A.x, B.x, f) * vw, cy = vy + lerp(A.y, B.y, f) * vh;
      g.strokeStyle = "#ffffff"; g.lineWidth = 1.5; g.beginPath(); g.arc(cx, cy, 9, 0, 7); g.stroke(); g.lineWidth = 1;
    } else if (M === "crop" && L.cr) {
      var c = L.cr; g.fillStyle = "rgba(10,10,14,0.62)";
      g.fillRect(vx, vy, vw, c.y - vy); g.fillRect(vx, c.y + c.h, vw, vy + vh - c.y - c.h); g.fillRect(vx, c.y, c.x - vx, c.h); g.fillRect(c.x + c.w, c.y, vx + vw - c.x - c.w, c.h);
      g.strokeStyle = "#ffffff"; g.lineWidth = 2; g.strokeRect(c.x, c.y, c.w, c.h); g.lineWidth = 1; g.strokeStyle = "rgba(255,255,255,0.45)";
      for (i = 1; i < 3; i++) { g.beginPath(); g.moveTo(c.x + c.w * i / 3, c.y); g.lineTo(c.x + c.w * i / 3, c.y + c.h); g.moveTo(c.x, c.y + c.h * i / 3); g.lineTo(c.x + c.w, c.y + c.h * i / 3); g.stroke(); }
      g.fillStyle = "#ffffff"; g.font = "700 11px " + FONT; g.fillText(CROPS[Math.floor(e / 5) % 4][2], c.x + 6, c.y + 12);
    } else if (M === "grade") {
      var wm = Math.sin(e * 0.5);
      g.fillStyle = wm > 0 ? "rgba(255,150,60," + (0.18 * wm) + ")" : "rgba(80,140,255," + (-0.16 * wm) + ")"; g.fillRect(vx, vy, vw, vh);
    } else if (M === "banner") {
      var gr = g.createLinearGradient(vx, 0, vx + vw * 0.6, 0); gr.addColorStop(0, "rgba(20,16,14," + Math.min(0.7, e * 0.35) + ")"); gr.addColorStop(1, "rgba(20,16,14,0)");
      g.fillStyle = gr; g.fillRect(vx, vy, vw, vh);
      var hd = HEAD[L.hd], nC = Math.floor(clamp((e - 2) / 3, 0, 1) * hd.length);
      if (e > 1.2) { g.fillStyle = "#ffffff"; g.font = "800 13px " + FONT; g.fillText("DIMPLEX", vx + 14, vy + 18); }
      g.fillStyle = "#ffffff"; g.font = "800 22px " + FONT; g.fillText(hd.slice(0, nC) + (nC < hd.length && e > 2 && Math.floor(e * 3) % 2 ? "|" : ""), vx + 14, vy + vh * 0.42);
      if (e > 5.5) { g.font = "500 12px " + FONT; g.fillStyle = "rgba(255,255,255," + clamp((e - 5.5) / 0.8, 0, 1) + ")"; g.fillText("Electric fireplaces for every room", vx + 14, vy + vh * 0.42 + 26); }
      if (e > 7.5) { g.fillStyle = "#E31837"; rrect(g, vx + 14, vy + vh * 0.42 + 44, 104, 26, 4); g.fill(); g.fillStyle = "#ffffff"; g.font = "700 11px " + FONT; g.fillText("Find a dealer", vx + 30, vy + vh * 0.42 + 57); }
    } else if (M === "slider") {
      var dx = vx + vw * (0.5 + 0.38 * Math.sin(e * 0.7));
      g.fillStyle = "rgba(120,120,135,0.38)"; g.fillRect(vx, vy, dx - vx, vh);
      g.strokeStyle = "#ffffff"; g.lineWidth = 2; g.beginPath(); g.moveTo(dx, vy); g.lineTo(dx, vy + vh); g.stroke(); g.lineWidth = 1;
      g.fillStyle = "#ffffff"; g.beginPath(); g.arc(dx, vy + vh / 2, 9, 0, 7); g.fill();
      g.fillStyle = "rgba(0,0,0,0.55)"; g.fillRect(vx + 6, vy + 6, 46, 18); g.fillRect(vx + vw - 46, vy + 6, 40, 18);
      g.fillStyle = "#ffffff"; g.font = "600 10px " + FONT; g.fillText("Before", vx + 12, vy + 15); g.fillText("After", vx + vw - 40, vy + 15);
    } else if (M === "export") {
      g.fillStyle = "rgba(0,0,0,0.45)"; g.fillRect(0, 0, w, h);
      var bx = 136, by = 100, k2 = clamp(e / 6, 0, 1);
      g.fillStyle = "#3a3a42"; rrect(g, bx, by, 240, 120, 8); g.fill();
      g.fillStyle = "#e7e7ee"; g.font = "700 12px " + FONT; g.fillText("Export", bx + 16, by + 20);
      g.fillStyle = "#b5b5c0"; g.font = "500 10px " + FONT; g.fillText(L.file + ".webp", bx + 16, by + 44); g.fillText(L.file.indexOf("--card") > 0 ? "800 × 800 px" : "1920 × 1080 px", bx + 16, by + 60);
      g.fillStyle = "#4b4b55"; g.fillRect(bx + 16, by + 80, 208, 8); g.fillStyle = k2 < 1 ? "#5b7cfa" : "#2fb37a"; g.fillRect(bx + 16, by + 80, 208 * k2, 8);
      g.fillStyle = "#e7e7ee"; g.fillText(k2 < 1 ? "Exporting " + Math.round(k2 * 100) + "%" : "Saved ✓", bx + 16, by + 104);
    }
    L.tex.needsUpdate = true;
  };
  /* the work switches about every 25 s, from a world schedule (the same edit on every screen) */
  var MP = 24, MJ = 0.5, ZP = 4.5, KEY = "photo", FLAT = { z:1, cx:320, cy:210 }, FULL = { x:56, y:28, w:376, h:280 };
  var FORCE_M = MODES.indexOf(SCREEN_FORCE) >= 0 ? SCREEN_FORCE : null;
  function modeOf(k){
    var r = wrng(KEY, k, 1), m = MODES[Math.floor(r() * MODES.length)], rp = wrng(KEY, k - 1, 1), pm = MODES[Math.floor(rp() * MODES.length)];
    if (m === pm) m = MODES[(MODES.indexOf(m) + 1) % MODES.length];
    return { m:FORCE_M || m, r:r };
  }
  function zoomT(k, j){ if (j < 0) return FLAT; var r = wrng(KEY + "z", k, j); return r() < 0.35 ? FLAT : { z:1.6 + 1.6 * r(), cx:180 + 290 * r(), cy:120 + 180 * r() }; }
  function mix(a, b, e){ return { z:lerp(a.z, b.z, e), cx:lerp(a.cx, b.cx, e), cy:lerp(a.cy, b.cy, e) }; }
  /* zoom and centre inside a zoom stretch that started at s0: eased from one spot to the next */
  function zoomIn(k, s0, t){ var j = Math.floor((t - s0) / ZP); return mix(zoomT(k, j - 1), zoomT(k, j), ease((t - s0 - j * ZP) / 1.6)); }
  function cropAt(i){
    var CR = CROPS[i % 4], vw = 376, vh = 280, cw = vw * 0.86, ch = cw * CR[1] / CR[0];
    if (ch > vh * 0.86) { ch = vh * 0.86; cw = ch * CR[0] / CR[1]; }
    return { x:56 + (vw - cw) / 2, y:28 + (vh - ch) / 2, w:cw, h:ch };
  }
  L.tick = function(t, dt){
    var k = gridAt(KEY, t, MP, MJ), s0 = gridStart(KEY, k, MP, MJ), mo = modeOf(k);
    if (k !== L.seg) { L.seg = k; L.file = FILES[Math.floor(mo.r() * FILES.length)]; L.hd = Math.floor(mo.r() * HEAD.length); }
    L.mode = mo.m; L.e = t - s0;
    var V;
    if (L.mode === "zoom") V = zoomIn(k, s0, t);
    else if (modeOf(k - 1).m === "zoom") { var p0 = gridStart(KEY, k - 1, MP, MJ); V = mix(zoomIn(k - 1, p0, s0), FLAT, ease(L.e / 1.6)); }
    else V = FLAT;
    L.z = V.z; L.cx = V.cx; L.cy = V.cy;
    if (L.mode === "crop") {
      var ci = Math.floor(L.e / 5), a = ci ? cropAt(ci - 1) : FULL, b = cropAt(ci), e2 = ease((L.e - ci * 5) / 1.0);
      L.cr = { x:lerp(a.x, b.x, e2), y:lerp(a.y, b.y, e2), w:lerp(a.w, b.w, e2), h:lerp(a.h, b.h, e2) };
    } else L.cr = null;
    L.draw();
  };
  L.draw();
  return L;
}
/* a screen that switches between real looking activities: inbox, spreadsheet, video call, slides, web page, chat */
var ACT_POOLS = {
  erica:["call", "mail", "slides", "call", "dash", "calendar", "kanban", "doc", "report"],
  allyson:["call", "slides", "mail", "sheet", "dash", "calendar", "report", "kanban", "doc"],
  stephanie:["web", "mail", "sheet", "chat", "flame", "cms", "doc", "search", "flame"],
  debbie:["sheet", "mail", "web", "sheet", "calc", "ship", "ticket", "search", "calc"],
  olivia:["slides", "web", "mail", "photo", "design", "palette", "video", "photo", "design"],
  carla:["sheet", "mail", "call", "web", "floor", "calendar", "kanban", "map", "ship"],
  luis:["web", "mail", "code", "cms", "dash", "ticket", "search", "code", "cms"],
  marissa:["mail", "chat", "design", "doc", "web", "sheet", "design", "mail", "palette"],
  _:["mail", "web", "sheet", "doc", "calendar", "dash", "search"]
};
/* product pages for the heat brands: Debbie works on Cadet and Convectair, not on the Dimplex fireplaces */
var HEAT_PAGES = {};
function heatPage(brand){
  if (HEAT_PAGES[brand]) return HEAT_PAGES[brand];
  var c = document.createElement("canvas"); c.width = 512; c.height = 320; var g = c.getContext("2d"), r = seeded(brand.length * 41);
  var col = brand === "Cadet" ? "#c8102e" : "#00558c";
  g.fillStyle = "#ffffff"; g.fillRect(0, 0, 512, 320);
  g.fillStyle = col; g.font = "900 22px " + FONT; g.textBaseline = "middle"; g.fillText(brand === "Cadet" ? "CADET" : "Convectair", 18, 22);
  g.fillStyle = "#c9ced4"; for (var i = 0; i < 5; i++) g.fillRect(230 + i * 52, 18, 38, 7);
  var gr = g.createLinearGradient(0, 44, 0, 170); gr.addColorStop(0, brand === "Cadet" ? "#f4efe9" : "#e9f1f7"); gr.addColorStop(1, "#ffffff");
  g.fillStyle = gr; g.fillRect(0, 44, 512, 130);
  /* the hero product: a baseboard or wall heater */
  g.fillStyle = "#f7f7f5"; g.strokeStyle = "#c3c9cf"; g.lineWidth = 2;
  if (brand === "Cadet") { g.fillRect(250, 110, 230, 34); g.strokeRect(250, 110, 230, 34); for (i = 0; i < 18; i++) { g.fillStyle = "#d6dadf"; g.fillRect(258 + i * 12, 116, 6, 22); } }
  else { g.fillRect(300, 62, 150, 96); g.strokeRect(300, 62, 150, 96); for (i = 0; i < 7; i++) { g.fillStyle = "#d6dadf"; g.fillRect(312, 72 + i * 11, 126, 5); } g.fillStyle = col; g.fillRect(420, 140, 20, 8); }
  g.fillStyle = "#2b3038"; g.fillRect(24, 80, 170, 14); g.fillStyle = "#8a96a3"; g.fillRect(24, 102, 120, 9);
  g.fillStyle = col; rrect(g, 24, 124, 86, 24, 5); g.fill();
  for (i = 0; i < 4; i++) { g.fillStyle = "#eef0f2"; g.fillRect(16 + i * 124, 190, 110, 82); g.fillStyle = "#ffffff"; g.fillRect(30 + i * 124, 220, 82, 16 + (i % 2) * 8); g.fillStyle = "#c3c9cf"; g.fillRect(16 + i * 124, 282, 80, 7); g.fillRect(16 + i * 124, 296, 54, 7); }
  return (HEAT_PAGES[brand] = c);
}
var PEERS = [["#6b5a4e", "#e8c4a4", "#3a2418"], ["#4f6b8c", "#f1d3c2", "#7a3b22"], ["#5c6e57", "#d9a27c", "#1e1512"], ["#7a6a8a", "#efcfbd", "#c9a05c"]];
function activityScreen(pool, seed, baseImg, ownerId){
  var L = liveCanvas(512, 320), r = seeded(seed), W = 512, H = 320;
  L.mode = pool[Math.floor(r() * pool.length)]; L.t0 = 0; L.seg = null; L.k = 0;
  L.rows = Array.from({ length:12 }, function(){ return { w:120 + r() * 220, s:60 + r() * 110, unread:r() < 0.4 }; });
  L.cells = Array.from({ length:60 }, function(){ return r() < 0.55; });
  L.slide = 0; L.scroll = 0; L.msgs = []; L.baseImg = baseImg || null;
  function bar(g, x, y, w, c){ g.fillStyle = c; g.fillRect(x, y, w, 6); }
  /* data for the extra screens, fixed per screen */
  L.series = Array.from({ length:14 }, function(_, i){ return 0.2 + 0.5 * (i / 13) + 0.25 * r(); });
  L.bars = Array.from({ length:6 }, function(){ return r(); });
  L.events = Array.from({ length:7 }, function(){ return { d:Math.floor(r() * 5), h:Math.floor(r() * 8), l:1 + Math.floor(r() * 2) }; });
  L.cards = Array.from({ length:9 }, function(_, i){ return { c:i % 4, y:Math.floor(i / 4) + (i % 2), tag:["#E31837", "#2fb3a3", "#e2ac2f", "#3b6fd8"][Math.floor(r() * 4)] }; });
  L.pins = Array.from({ length:9 }, function(){ return [40 + r() * 430, 60 + r() * 220]; });
  var DRAW = {
    /* ---------- more work on screen ---------- */
    /* analytics dashboard: KPI tiles counting up, a line chart drawing itself, bars growing */
    dash:function(g, t){
      var k = L.k * 0.25;
      g.fillStyle = "#f4f6f9"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#1f2a44"; g.fillRect(0, 0, 70, H);
      for (var i = 0; i < 6; i++) { g.fillStyle = i === 1 ? "#E31837" : "#3a4a6b"; rrect(g, 18, 40 + i * 34, 34, 20, 5); g.fill(); }
      var kp = [["#E31837", 1840], ["#2fb3a3", 326], ["#3b6fd8", 57], ["#e2ac2f", 12]];
      kp.forEach(function(q, j){
        g.fillStyle = "#ffffff"; rrect(g, 82 + j * 106, 12, 98, 56, 6); g.fill();
        bar(g, 92 + j * 106, 22, 40, "#a7b0bf");
        g.fillStyle = "#1f2a44"; g.font = "700 18px " + FONT; g.textBaseline = "middle";
        g.fillText(String(Math.round(q[1] * Math.min(1, k * 1.6 + 0.2) + (k > 0.6 ? Math.floor(t * 0.7 + j) % 9 : 0))), 92 + j * 106, 48);
        g.fillStyle = q[0]; g.fillRect(82 + j * 106, 64, 98 * Math.min(1, k * 1.5), 4);
      });
      g.fillStyle = "#ffffff"; rrect(g, 82, 80, 270, 228, 6); g.fill();
      g.strokeStyle = "#eef0f4"; g.lineWidth = 1;
      for (i = 0; i < 5; i++) { g.beginPath(); g.moveTo(96, 110 + i * 40); g.lineTo(338, 110 + i * 40); g.stroke(); }
      var pts = L.series, n = Math.max(2, Math.floor(pts.length * Math.min(1, (k % 1.6) * 1.1)));
      g.strokeStyle = "#E31837"; g.lineWidth = 3; g.beginPath();
      for (i = 0; i < n; i++) { var px = 98 + i * (238 / (pts.length - 1)), py = 280 - pts[i] * 160; if (i) g.lineTo(px, py); else g.moveTo(px, py); }
      g.stroke();
      g.fillStyle = "#E31837"; g.beginPath(); g.arc(98 + (n - 1) * (238 / (pts.length - 1)), 280 - pts[n - 1] * 160, 4, 0, 7); g.fill();
      g.fillStyle = "#ffffff"; rrect(g, 362, 80, 140, 228, 6); g.fill();
      for (i = 0; i < 6; i++) { var bh = (0.3 + L.bars[i] * 0.7) * 150 * Math.min(1, k * 2 - i * 0.12); if (bh > 0) { g.fillStyle = i === 5 ? "#E31837" : "#c9d2e0"; g.fillRect(374 + i * 21, 290 - bh, 14, bh); } }
    },
    /* calendar: week view, a new meeting gets dragged in */
    calendar:function(g, t){
      g.fillStyle = "#ffffff"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#0f6cbd"; g.fillRect(0, 0, W, 26); bar(g, 12, 10, 80, "#cfe4fa");
      g.fillStyle = "#faf9f8"; g.fillRect(0, 26, W, 24);
      for (var d = 0; d < 5; d++) { bar(g, 70 + d * 88, 35, 36, "#605e5c"); }
      g.strokeStyle = "#edebe9"; g.lineWidth = 1;
      for (var h = 0; h < 10; h++) { g.beginPath(); g.moveTo(50, 50 + h * 27); g.lineTo(W, 50 + h * 27); g.stroke(); bar(g, 12, 47 + h * 27, 22, "#a19f9d"); }
      for (d = 0; d <= 5; d++) { g.beginPath(); g.moveTo(56 + d * 88, 50); g.lineTo(56 + d * 88, H); g.stroke(); }
      var cols = ["#c7e0f4", "#f4d9c7", "#d5ecd4", "#e8d5f2"];
      L.events.forEach(function(e, j){ g.fillStyle = cols[j % 4]; rrect(g, 59 + e.d * 88, 52 + e.h * 27, 82, e.l * 27 - 4, 4); g.fill(); g.fillStyle = "#0f6cbd"; g.fillRect(59 + e.d * 88, 52 + e.h * 27, 3, e.l * 27 - 4); bar(g, 66 + e.d * 88, 58 + e.h * 27, 50, "#605e5c"); });
      var f = (L.k * 0.2) % 1, dx = 59 + 3 * 88, dy = 52 + 6 * 27, sx = 300, sy = 280;
      var mx = lerp(sx, dx, ease(Math.min(1, f * 2))), my = lerp(sy, dy, ease(Math.min(1, f * 2)));
      g.fillStyle = "rgba(227,24,55,0.85)"; rrect(g, mx, my, 82, 50, 4); g.fill(); bar(g, mx + 7, my + 7, 46, "#ffffff");
      g.fillStyle = "#1d1d1d"; g.beginPath(); g.moveTo(mx + 60, my + 30); g.lineTo(mx + 70, my + 44); g.lineTo(mx + 63, my + 43); g.closePath(); g.fill();
    },
    /* kanban board: cards slide from one column to the next */
    kanban:function(g, t){
      g.fillStyle = "#f6f7fb"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#f06a6a"; g.fillRect(0, 0, W, 24); bar(g, 12, 9, 70, "#ffffff");
      var cn = ["#a7b0bf", "#e2ac2f", "#3b6fd8", "#2fb3a3"];
      for (var c = 0; c < 4; c++) { g.fillStyle = "#eceef4"; rrect(g, 10 + c * 125, 34, 117, 278, 6); g.fill(); bar(g, 20 + c * 125, 44, 50, cn[c]); }
      var step = Math.floor(L.k * 0.15), f = (L.k * 0.15) % 1;
      L.cards.forEach(function(cd, j){
        var col = (cd.c + (j === step % L.cards.length ? (f > 0.5 ? 1 : 0) : 0) + Math.floor((step + L.cards.length - j) / L.cards.length)) % 4;
        var x = 16 + col * 125, y = 60 + cd.y * 58;
        if (j === step % L.cards.length && f > 0.3 && f < 0.5) x += (f - 0.3) / 0.2 * 125, y -= 6;
        g.fillStyle = "rgba(0,0,0,0.08)"; rrect(g, x + 2, y + 3, 105, 50, 5); g.fill();
        g.fillStyle = "#ffffff"; rrect(g, x, y, 105, 50, 5); g.fill();
        bar(g, x + 8, y + 10, 70 - (j % 3) * 12, "#323130"); bar(g, x + 8, y + 22, 50, "#c8c6c4");
        g.fillStyle = cd.tag; rrect(g, x + 8, y + 34, 30, 8, 4); g.fill();
      });
    },
    /* writing a document: lines appear word by word */
    doc:function(g, t){
      g.fillStyle = "#e9e9e9"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#2b579a"; g.fillRect(0, 0, W, 24); bar(g, 12, 9, 60, "#ffffff");
      g.fillStyle = "#f3f3f3"; g.fillRect(0, 24, W, 22); for (var i = 0; i < 9; i++) bar(g, 14 + i * 30, 32, 18, "#8a8886");
      g.fillStyle = "#ffffff"; g.fillRect(96, 54, 320, 266);
      var typed = L.k * 6, y = 74;
      bar(g, 116, 70, 150, "#2b579a"); y = 94;
      for (i = 0; i < 18; i++) {
        var w = i % 6 === 5 ? 0 : 260 - ((i * 47) % 90); if (!w) { y += 12; continue; }
        var vis = Math.max(0, Math.min(w, (typed - i * 1.2) * 60)); if (vis <= 0) { g.fillStyle = "#1d1d1d"; if (Math.sin(t * 6) > 0) g.fillRect(116, y - 2, 1.5, 10); break; }
        bar(g, 116, y, vis, "#605e5c"); y += 14; if (y > 300) break;
      }
    },
    /* finding a manual: search results that load and scroll */
    search:function(g, t){
      g.fillStyle = "#ffffff"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#f1f3f4"; rrect(g, 60, 14, 380, 28, 14); g.fill();
      var q = Math.min(14, Math.floor(L.k * 3)); for (var i = 0; i < q; i++) { g.fillStyle = "#3c4043"; g.fillRect(78 + i * 9, 25, 6, 7); }
      if (q >= 14) {
        var off = ((L.k * 3 - 14) * 6) % 140;
        for (i = 0; i < 7; i++) { var y = 66 + i * 52 - off; if (y < 50 || y > H) continue; bar(g, 60, y, 160, "#5f6368"); g.fillStyle = "#1a0dab"; g.fillRect(60, y + 12, 220 - (i * 23) % 80, 9); bar(g, 60, y + 28, 340, "#bdc1c6"); bar(g, 60, y + 38, 260, "#bdc1c6"); }
      }
    },
    /* product page editor: fields fill in, then Save */
    cms:function(g, t){
      g.fillStyle = "#ffffff"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#232429"; g.fillRect(0, 0, W, 26); bar(g, 12, 10, 50, "#ffffff"); bar(g, 80, 10, 40, "#8a8f99"); bar(g, 130, 10, 40, "#8a8f99");
      g.fillStyle = "#003ecc"; rrect(g, 420, 34, 80, 24, 4); g.fill(); bar(g, 436, 43, 46, "#ffffff");
      var f = L.k * 0.5;
      for (var i = 0; i < 5; i++) {
        var y = 72 + i * 48; bar(g, 20, y, 70, "#232429");
        g.strokeStyle = i === Math.floor(f) % 5 ? "#003ecc" : "#c9ccd2"; g.lineWidth = i === Math.floor(f) % 5 ? 2 : 1; g.strokeRect(20, y + 12, i === 3 ? 300 : 460, i === 3 ? 26 : 22);
        var fill = Math.max(0, Math.min(1, f - i)) * (i === 3 ? 280 : 300);
        if (fill > 0) bar(g, 28, y + 20, fill, "#55565b");
      }
      g.fillStyle = "#eef0f3"; g.fillRect(340, 216, 160, 90);
      if (f > 3.5) { g.fillStyle = "#c9ccd2"; g.fillRect(350, 226, 140, 70); g.fillStyle = "#E31837"; g.fillRect(380, 250, 80, 22); }
      if ((f % 5) > 4.6) { g.fillStyle = "#e6f4ea"; g.fillRect(0, 26, W, 22); bar(g, 20, 34, 140, "#1e8e3e"); }
    },
    /* a fireplace product viewer: flames dancing, the colour picker cycling */
    flame:function(g, t){
      g.fillStyle = "#16181c"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#24272d"; g.fillRect(0, 0, W, 24); bar(g, 12, 9, 80, "#E31837");
      g.fillStyle = "#0b0c0e"; g.fillRect(70, 60, 300, 170); g.strokeStyle = "#3a3d44"; g.lineWidth = 6; g.strokeRect(70, 60, 300, 170);
      var hues = [[255, 140, 40], [80, 150, 255], [230, 60, 160]], hc = hues[Math.floor(L.k * 0.08) % 3];
      for (var i = 0; i < 16; i++) {
        var fx = 90 + i * 17, fh = 50 + 40 * Math.abs(Math.sin(t * 3.1 + i * 1.7)) + 20 * Math.sin(t * 5.3 + i);
        var gr = g.createLinearGradient(0, 200, 0, 200 - fh); gr.addColorStop(0, "rgba(" + hc + ",0.95)"); gr.addColorStop(1, "rgba(" + hc + ",0)");
        g.fillStyle = gr; g.beginPath(); g.moveTo(fx - 9, 205); g.quadraticCurveTo(fx, 205 - fh * 1.2, fx + 9, 205); g.fill();
      }
      g.fillStyle = "#3b2a20"; g.fillRect(90, 200, 260, 14);
      for (i = 0; i < 3; i++) { g.fillStyle = "rgb(" + hues[i] + ")"; g.beginPath(); g.arc(410, 90 + i * 40, 13, 0, 7); g.fill(); if (i === Math.floor(L.k * 0.08) % 3) { g.strokeStyle = "#ffffff"; g.lineWidth = 2; g.beginPath(); g.arc(410, 90 + i * 40, 17, 0, 7); g.stroke(); } }
      bar(g, 70, 250, 200, "#c9ccd2"); bar(g, 70, 264, 150, "#6b6f78"); bar(g, 70, 278, 170, "#6b6f78");
    },
    /* heat loss calculator: room size slider moving, the wattage answer updating */
    calc:function(g, t){
      g.fillStyle = "#f5f7fa"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#00558c"; g.fillRect(0, 0, W, 26); bar(g, 12, 10, 90, "#ffffff");
      var v = 0.5 + 0.45 * Math.sin(L.k * 0.4);
      ["#00558c", "#c8102e", "#2b3038"].forEach(function(c, j){
        var y = 60 + j * 60, val = j === 0 ? v : 0.3 + 0.2 * Math.sin(L.k * 0.25 + j);
        bar(g, 30, y, 90, "#2b3038"); g.fillStyle = "#dfe4ea"; rrect(g, 30, y + 18, 260, 8, 4); g.fill();
        g.fillStyle = c; rrect(g, 30, y + 18, 260 * val, 8, 4); g.fill(); g.fillStyle = "#ffffff"; g.strokeStyle = c; g.lineWidth = 3; g.beginPath(); g.arc(30 + 260 * val, y + 22, 9, 0, 7); g.fill(); g.stroke();
      });
      g.fillStyle = "#ffffff"; rrect(g, 320, 50, 170, 150, 8); g.fill();
      bar(g, 340, 70, 80, "#8a96a3");
      g.fillStyle = "#00558c"; g.font = "800 34px " + FONT; g.textBaseline = "middle"; g.fillText(Math.round((500 + v * 2500) / 250) * 250 + " W", 340, 120);
      bar(g, 340, 160, 120, "#c3c9cf"); bar(g, 340, 174, 90, "#c3c9cf");
      for (var i = 0; i < 3; i++) { g.fillStyle = "#ffffff"; rrect(g, 30 + i * 158, 236, 148, 70, 6); g.fill(); g.fillStyle = "#dfe4ea"; g.fillRect(44 + i * 158, 256, 120, 16); bar(g, 44 + i * 158, 284, 80, "#2b3038"); }
    },
    /* shipment tracker: a truck moving along the route, stops ticking off */
    ship:function(g, t){
      g.fillStyle = "#eef2f5"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#2b3038"; g.fillRect(0, 0, W, 26); bar(g, 12, 10, 90, "#ffffff");
      g.strokeStyle = "#c3cbd3"; g.lineWidth = 6; g.lineCap = "round"; g.beginPath(); g.moveTo(40, 230); g.bezierCurveTo(140, 80, 300, 300, 470, 90); g.stroke();
      var f = (L.k * 0.06) % 1, tt = f, x = Math.pow(1 - tt, 3) * 40 + 3 * Math.pow(1 - tt, 2) * tt * 140 + 3 * (1 - tt) * tt * tt * 300 + tt * tt * tt * 470, y = Math.pow(1 - tt, 3) * 230 + 3 * Math.pow(1 - tt, 2) * tt * 80 + 3 * (1 - tt) * tt * tt * 300 + tt * tt * tt * 90;
      [[40, 230, 0], [180, 175, 0.3], [330, 200, 0.62], [470, 90, 1]].forEach(function(s){ g.fillStyle = f >= s[2] ? "#2fb3a3" : "#ffffff"; g.strokeStyle = "#2fb3a3"; g.lineWidth = 3; g.beginPath(); g.arc(s[0], s[1], 9, 0, 7); g.fill(); g.stroke(); });
      g.fillStyle = "#E31837"; rrect(g, x - 14, y - 10, 28, 18, 3); g.fill(); g.fillStyle = "#2b3038"; g.beginPath(); g.arc(x - 7, y + 9, 4, 0, 7); g.arc(x + 7, y + 9, 4, 0, 7); g.fill();
      g.fillStyle = "#ffffff"; rrect(g, 20, 250, 472, 58, 6); g.fill(); bar(g, 36, 266, 120, "#2b3038"); g.fillStyle = "#2fb3a3"; g.fillRect(36, 284, 440 * f, 8); g.strokeStyle = "#dfe4ea"; g.lineWidth = 1; g.strokeRect(36, 284, 440, 8);
    },
    /* support tickets: new ones arrive at the top, one gets solved and turns green */
    ticket:function(g, t){
      g.fillStyle = "#ffffff"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#0b3954"; g.fillRect(0, 0, W, 26); bar(g, 12, 10, 70, "#ffffff");
      var n = Math.floor(L.k * 0.3), f = (L.k * 0.3) % 1;
      for (var i = 0; i < 9; i++) {
        var id = n - i, y = 36 + i * 31 + (i === 0 ? -20 * (1 - Math.min(1, f * 4)) : 0); if (y > H) break;
        g.fillStyle = i % 2 ? "#ffffff" : "#f7f9fb"; g.fillRect(0, y, W, 30);
        var st = ((id * 7) % 5 + 5) % 5, solved = i === 3 && f > 0.6;
        g.fillStyle = solved ? "#2fb3a3" : ["#E31837", "#e2ac2f", "#3b6fd8", "#a7b0bf", "#e2ac2f"][st]; rrect(g, 14, y + 9, 44, 12, 6); g.fill();
        bar(g, 72, y + 8, 160 + ((id * 37) % 120 + 120) % 120, "#323130"); bar(g, 72, y + 18, 90, "#a19f9d");
        bar(g, 420, y + 12, 60, "#a19f9d");
      }
    },
    /* photo editing: sliders, a crop frame and the before/after line */
    photo:function(g, t){
      g.fillStyle = "#2b2b2b"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#1e1e1e"; g.fillRect(0, 0, W, 22); g.fillRect(0, 22, 36, H); g.fillRect(400, 22, 112, H);
      for (var i = 0; i < 8; i++) { g.fillStyle = i === 2 ? "#31a8ff" : "#5a5a5a"; g.fillRect(10, 34 + i * 28, 16, 16); }
      var img = L.baseImg; g.save(); g.beginPath(); g.rect(46, 34, 344, 274); g.clip();
      if (img) g.drawImage(img, 46, 34, 344, 274); else { var gr = g.createLinearGradient(46, 34, 390, 308); gr.addColorStop(0, "#d9b48f"); gr.addColorStop(1, "#5a3a2a"); g.fillStyle = gr; g.fillRect(46, 34, 344, 274); }
      var split = 46 + 344 * (0.5 + 0.4 * Math.sin(L.k * 0.3));
      g.fillStyle = "rgba(255,190,120,0.18)"; g.fillRect(split, 34, 390 - split, 274); g.restore();
      g.fillStyle = "#ffffff"; g.fillRect(split - 1, 34, 2, 274);
      var cx = 70 + 20 * Math.sin(L.k * 0.2), cy = 56 + 14 * Math.cos(L.k * 0.2);
      g.strokeStyle = "#ffffff"; g.lineWidth = 1.5; g.setLineDash([6, 4]); g.strokeRect(cx, cy, 300 - 40 * Math.sin(L.k * 0.2), 230); g.setLineDash([]);
      for (i = 0; i < 6; i++) { bar(g, 410, 40 + i * 42, 50, "#a0a0a0"); g.fillStyle = "#4a4a4a"; g.fillRect(410, 56 + i * 42, 90, 3); g.fillStyle = "#ffffff"; g.beginPath(); g.arc(410 + 90 * (0.5 + 0.35 * Math.sin(L.k * 0.4 + i * 1.3)), 57.5 + i * 42, 5, 0, 7); g.fill(); }
    },
    /* layout design: shapes snapping into a banner, layers panel on the left */
    design:function(g, t){
      g.fillStyle = "#e5e5e5"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#2c2c2c"; g.fillRect(0, 0, W, 24);
      g.fillStyle = "#ffffff"; g.fillRect(0, 24, 100, H); g.fillRect(412, 24, 100, H);
      for (var i = 0; i < 8; i++) bar(g, 12, 38 + i * 22, 60 - (i % 3) * 10, i === Math.floor(L.k * 0.4) % 8 ? "#0d99ff" : "#b3b3b3");
      g.fillStyle = "#ffffff"; g.fillRect(118, 60, 276, 200);
      var f = (L.k * 0.12) % 1, e = ease(Math.min(1, f * 2.5));
      g.fillStyle = "#E31837"; g.fillRect(lerp(300, 132, e), 74, 120, 16);
      g.fillStyle = "#2b3038"; g.fillRect(132, lerp(250, 100, ease(Math.min(1, Math.max(0, f * 2.5 - 0.3)))), 160, 10);
      g.fillStyle = "#e2ac2f"; g.beginPath(); g.arc(lerp(160, 330, ease(Math.min(1, Math.max(0, f * 2.5 - 0.6)))), 180, 40, 0, 7); g.fill();
      g.fillStyle = "#E31837"; rrect(g, 132, 214, 80, 26, 13); g.fill();
      g.strokeStyle = "#0d99ff"; g.lineWidth = 1.5; g.strokeRect(128, 70, 128, 24);
      for (i = 0; i < 7; i++) bar(g, 424, 40 + i * 26, 70, "#b3b3b3");
    },
    /* colour palette: swatches being compared, hex values updating */
    palette:function(g, t){
      g.fillStyle = "#fafafa"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#2c2c2c"; g.fillRect(0, 0, W, 24); bar(g, 12, 9, 70, "#ffffff");
      var base = ["#E31837", "#2b3038", "#f2f0eb", "#c9ad84", "#2a9d8f", "#e2ac2f", "#3b6fd8", "#7a4d9e"];
      for (var i = 0; i < 8; i++) {
        var x = 20 + (i % 4) * 122, y = 40 + Math.floor(i / 4) * 140, sel = i === Math.floor(L.k * 0.3) % 8;
        g.fillStyle = base[i]; rrect(g, x, y + (sel ? -4 : 0), 110, 90, 8); g.fill();
        if (sel) { g.strokeStyle = "#0d99ff"; g.lineWidth = 3; rrect(g, x - 3, y - 7, 116, 96, 9); g.stroke(); }
        bar(g, x, y + 100, 60, "#2c2c2c"); bar(g, x, y + 112, 40, "#a0a0a0");
      }
    },
    /* video edit: a timeline with clips, the playhead running across */
    video:function(g, t){
      g.fillStyle = "#1b1b1f"; g.fillRect(0, 0, W, H);
      var img = L.baseImg; if (img) g.drawImage(img, 106, 20, 300, 170); else { g.fillStyle = "#3a3d44"; g.fillRect(106, 20, 300, 170); }
      g.fillStyle = "rgba(0,0,0,0.4)"; g.fillRect(106, 170, 300, 20); g.fillStyle = "#ffffff"; g.fillRect(110, 178, 292 * ((L.k * 0.05) % 1), 3);
      var cl = ["#6a5acd", "#2fb3a3", "#e2ac2f", "#E31837", "#3b6fd8"];
      for (var tr = 0; tr < 3; tr++) { var x = 10; for (var i = 0; i < 5; i++) { var w = 40 + ((i * 53 + tr * 31) % 70); g.fillStyle = cl[(i + tr) % 5]; rrect(g, x, 212 + tr * 32, w, 26, 4); g.fill(); x += w + 4; } }
      var ph = 10 + 490 * ((L.k * 0.05) % 1); g.fillStyle = "#ff3b3b"; g.fillRect(ph, 204, 2, 112); g.beginPath(); g.moveTo(ph - 5, 200); g.lineTo(ph + 7, 200); g.lineTo(ph + 1, 208); g.fill();
    },
    /* booth floor plan: furniture pieces dropping into the stand */
    floor:function(g, t){
      g.fillStyle = "#ffffff"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#e2ac2f"; g.fillRect(0, 0, W, 24); bar(g, 12, 9, 80, "#ffffff");
      g.strokeStyle = "#e8eaee"; g.lineWidth = 1; for (var i = 0; i < 22; i++) { g.beginPath(); g.moveTo(i * 24, 24); g.lineTo(i * 24, H); g.stroke(); } for (i = 0; i < 13; i++) { g.beginPath(); g.moveTo(0, 24 + i * 24); g.lineTo(W, 24 + i * 24); g.stroke(); }
      g.strokeStyle = "#2b3038"; g.lineWidth = 3; g.strokeRect(96, 72, 312, 216);
      var items = [[110, 86, 120, 30, "#E31837"], [300, 86, 94, 60, "#2b3038"], [120, 200, 70, 70, "#3b6fd8"], [230, 230, 150, 40, "#c9ad84"], [340, 160, 50, 50, "#2fb3a3"]];
      var n = Math.floor(L.k * 0.2) % (items.length + 3);
      items.forEach(function(it, j){ if (j > n) return; var drop = j === n ? 1 - ease(Math.min(1, ((L.k * 0.2) % 1) * 3)) : 0; g.fillStyle = it[4]; g.globalAlpha = 1 - drop * 0.6; g.fillRect(it[0], it[1] - drop * 30, it[2], it[3]); g.globalAlpha = 1; });
    },
    /* dealer map: pins dropping onto the map one by one */
    map:function(g, t){
      g.fillStyle = "#e8eef0"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#cfe3ea"; g.beginPath(); g.moveTo(0, 220); g.bezierCurveTo(120, 180, 200, 300, 330, 250); g.lineTo(512, 290); g.lineTo(512, 320); g.lineTo(0, 320); g.fill();
      g.strokeStyle = "#ffffff"; g.lineWidth = 5; [[0, 90, 512, 140], [140, 0, 220, 320], [300, 0, 380, 320], [0, 30, 512, 260]].forEach(function(r){ g.beginPath(); g.moveTo(r[0], r[1]); g.lineTo(r[2], r[3]); g.stroke(); });
      var n = Math.floor(L.k * 0.5) % (L.pins.length + 4);
      L.pins.forEach(function(pn, j){ if (j > n) return; var dy = j === n ? -20 * (1 - ease(((L.k * 0.5) % 1))) : 0; g.fillStyle = "#E31837"; g.beginPath(); g.arc(pn[0], pn[1] - 12 + dy, 7, Math.PI, 0); g.lineTo(pn[0], pn[1] + dy); g.closePath(); g.fill(); g.fillStyle = "#ffffff"; g.beginPath(); g.arc(pn[0], pn[1] - 12 + dy, 2.5, 0, 7); g.fill(); });
      g.fillStyle = "#ffffff"; rrect(g, 12, 12, 170, 30, 15); g.fill(); bar(g, 28, 24, 110, "#8a96a3");
    },
    /* writing code: a new line typed at the bottom, the file scrolling */
    code:function(g, t){
      g.fillStyle = "#1e1f24"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#16171b"; g.fillRect(0, 0, 90, H); for (var i = 0; i < 10; i++) bar(g, 12, 14 + i * 18, 50 - (i % 3) * 10, i === 3 ? "#d7d7d7" : "#5c5f66");
      var cols = ["#c678dd", "#61afef", "#98c379", "#e5c07b", "#abb2bf", "#56b6c2"], typed = L.k * 4, top = Math.max(0, Math.floor(typed / 4) - 14);
      for (var ln = 0; ln < 16; ln++) {
        var li = top + ln, y = 12 + ln * 19, ind = ((li * 7) % 4) * 16, prog = Math.min(1, Math.max(0, typed / 4 - li));
        if (prog <= 0) { if (Math.sin(t * 6) > 0) { g.fillStyle = "#ffffff"; g.fillRect(104 + ind, y, 2, 12); } break; }
        g.fillStyle = "#4b4e57"; g.fillRect(96, y + 3, 4, 6);
        var x = 108 + ind, segs = 2 + (li * 5) % 4, budget = prog * 300;
        for (var s2 = 0; s2 < segs && budget > 0; s2++) { var w = Math.min(budget, 20 + ((li * 31 + s2 * 17) % 60)); g.fillStyle = cols[(li + s2) % cols.length]; g.fillRect(x, y + 3, w, 7); x += w + 7; budget -= w + 7; }
      }
    },
    /* sales report: a donut chart filling, a legend and numbers */
    report:function(g, t){
      g.fillStyle = "#ffffff"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#2b3038"; g.fillRect(0, 0, W, 26); bar(g, 12, 10, 90, "#ffffff");
      var f = Math.min(1, (L.k * 0.2) % 1.6), cols = ["#E31837", "#2b3038", "#3b6fd8", "#e2ac2f"], parts = [0.42, 0.26, 0.2, 0.12], a = -Math.PI / 2;
      parts.forEach(function(pp, j){ var sweep = pp * Math.PI * 2 * f; g.strokeStyle = cols[j]; g.lineWidth = 34; g.beginPath(); g.arc(140, 170, 80, a, a + sweep); g.stroke(); a += sweep; });
      g.fillStyle = "#2b3038"; g.font = "800 26px " + FONT; g.textAlign = "center"; g.textBaseline = "middle"; g.fillText(Math.round(100 * f) + "%", 140, 170); g.textAlign = "left";
      parts.forEach(function(pp, j){ g.fillStyle = cols[j]; g.fillRect(280, 80 + j * 44, 16, 16); bar(g, 306, 82 + j * 44, 100, "#2b3038"); bar(g, 306, 94 + j * 44, 60, "#a7b0bf"); });
    },
    mail:function(g, t){
      g.fillStyle = "#ffffff"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#0f6cbd"; g.fillRect(0, 0, W, 26); bar(g, 12, 10, 60, "#cfe4fa");
      g.fillStyle = "#f3f2f1"; g.fillRect(0, 26, 110, H);
      for (var i = 0; i < 7; i++) bar(g, 14, 44 + i * 22, 70 - (i % 3) * 12, i === 0 ? "#0f6cbd" : "#a19f9d");
      var off = (L.k % 1) * 26;
      for (i = 0; i < 10; i++) {
        var row = L.rows[(i + Math.floor(L.k)) % L.rows.length], y = 34 + i * 28 - off + 26;
        if (y < 30 || y > H) continue;
        g.fillStyle = i === 0 ? "#deecf9" : "#ffffff"; g.fillRect(112, y - 4, W - 112, 27);
        if (row.unread) { g.fillStyle = "#0f6cbd"; g.fillRect(112, y - 4, 3, 27); }
        bar(g, 124, y, row.s, row.unread ? "#323130" : "#605e5c"); bar(g, 124, y + 11, row.w, "#c8c6c4");
        g.fillStyle = "#e1dfdd"; g.fillRect(112, y + 22, W - 112, 1);
      }
    },
    sheet:function(g, t){
      g.fillStyle = "#ffffff"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#107c41"; g.fillRect(0, 0, W, 24); bar(g, 12, 9, 70, "#c6efce");
      g.fillStyle = "#f3f3f3"; g.fillRect(0, 24, W, 18); g.fillRect(0, 24, 26, H);
      g.strokeStyle = "#e1e1e1"; g.lineWidth = 1;
      for (var c = 0; c <= 6; c++) { g.beginPath(); g.moveTo(26 + c * 81, 42); g.lineTo(26 + c * 81, H); g.stroke(); }
      for (var rr = 0; rr <= 13; rr++) { g.beginPath(); g.moveTo(0, 42 + rr * 21); g.lineTo(W, 42 + rr * 21); g.stroke(); }
      var filled = Math.floor(L.k * 3) % 60;
      for (var i = 0; i < 60; i++) {
        if (!L.cells[i] && i > filled) continue;
        var cx = 30 + (i % 6) * 81, cy = 48 + Math.floor(i / 6) * 21;
        if (cy > H - 10) continue;
        bar(g, cx + 4, cy + 2, 30 + ((i * 37) % 40), i % 6 === 0 ? "#323130" : "#8a8886");
      }
      var sel = filled % 60; g.strokeStyle = "#107c41"; g.lineWidth = 2; g.strokeRect(26 + (sel % 6) * 81, 42 + Math.floor(sel / 6) * 21, 81, 21);
    },
    call:function(g, t){
      g.fillStyle = "#1f1f1f"; g.fillRect(0, 0, W, H);
      var tiles = [["#5b6b8c", "#e9b996"], ["#7a5a4a", "#f1d3c2"], ["#4c6a5a", "#d9a27c"], ["#6a4c6a", "#efcfbd"]];
      var speak = Math.floor(t / 3) % 4;
      tiles.forEach(function(tl, i){
        var x = 10 + (i % 2) * 248, y = 10 + Math.floor(i / 2) * 140;
        g.fillStyle = tl[0]; rrect(g, x, y, 240, 130, 8); g.fill();
        g.fillStyle = tl[1]; g.beginPath(); g.arc(x + 120, y + 58, 26, 0, 7); g.fill();
        g.fillStyle = "rgba(0,0,0,0.25)"; rrect(g, x + 70, y + 88, 100, 50, 20); g.fill();
        if (i === speak) { g.strokeStyle = "#7f85f5"; g.lineWidth = 3; rrect(g, x + 1, y + 1, 238, 128, 8); g.stroke(); }
      });
      g.fillStyle = "#c4314b"; rrect(g, W / 2 - 22, H - 26, 44, 18, 9); g.fill();
    },
    /* the Friday team call: a tile for everyone in it, whoever talks gets the purple frame */
    team:function(g, t){
      var who = (typeof PEOPLE !== "undefined" ? PEOPLE : []).filter(function(q){ return !q.guest && ((q.act && q.act.n === "vcall") || (q.remote && !q.offline)); });
      g.fillStyle = "#1f1f1f"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#3d3e66"; g.fillRect(0, 0, W, 22); bar(g, 12, 8, 110, "#c5c7f0");
      var n = Math.max(1, who.length), cols = n <= 4 ? 2 : n <= 9 ? 3 : 4, rows = Math.ceil(n / cols), tw = (W - 12) / cols, th = (H - 58) / rows;
      var speak = TEAMCALL.speaker;
      g.font = "bold 11px Segoe UI, Arial, sans-serif"; g.textBaseline = "alphabetic";
      who.forEach(function(q, i){
        var x = 6 + (i % cols) * tw, y = 26 + Math.floor(i / cols) * th, h = q.id.length * 37 % 360;
        g.fillStyle = "hsl(" + h + ",22%,32%)"; rrect(g, x + 2, y + 2, tw - 4, th - 4, 6); g.fill();
        var r = Math.min(tw, th) * 0.2, nod = q === speak ? Math.sin(t * 6) * 1.5 : 0;
        g.fillStyle = "hsl(" + (20 + h % 20) + ",40%,72%)"; g.beginPath(); g.arc(x + tw / 2, y + th * 0.44 + nod, r, 0, 7); g.fill();
        g.fillStyle = "rgba(0,0,0,0.28)"; rrect(g, x + tw / 2 - r * 1.8, y + th * 0.44 + r * 1.2, r * 3.6, th * 0.3, r); g.fill();
        g.fillStyle = "rgba(0,0,0,0.45)"; rrect(g, x + 6, y + th - 20, Math.min(tw - 12, 8 + q.name.length * 7), 14, 3); g.fill();
        g.fillStyle = "#fff"; g.fillText(q.name, x + 10, y + th - 9);
        if (q === speak) { g.strokeStyle = "#7f85f5"; g.lineWidth = 3; rrect(g, x + 3, y + 3, tw - 6, th - 6, 6); g.stroke(); }
      });
      g.fillStyle = "#c4314b"; rrect(g, W / 2 - 22, H - 24, 44, 16, 8); g.fill();
      g.fillStyle = "#3b3a39"; [-80, -50, 50, 80].forEach(function(dx){ g.beginPath(); g.arc(W / 2 + dx, H - 16, 8, 0, 7); g.fill(); });
    },
    /* a one to one video call: the other person big, yourself small in the corner */
    call1:function(g, t){
      var who = PEERS[L.peer || 0];
      g.fillStyle = "#292929"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#3d3e66"; g.fillRect(0, 0, W, 24); bar(g, 12, 9, 90, "#c5c7f0");
      var bg = g.createLinearGradient(0, 30, 0, H - 40); bg.addColorStop(0, who[0]); bg.addColorStop(1, "#2a2a2e");
      g.fillStyle = bg; rrect(g, 10, 30, W - 20, H - 74, 8); g.fill();
      var nod = Math.sin(t * 2.3) * 3, talk = Math.abs(Math.sin(t * 7)) * 4;
      g.fillStyle = who[2]; g.beginPath(); g.ellipse(W / 2, 112 + nod, 50, 56, 0, Math.PI, 0); g.fill(); g.fillRect(W / 2 - 50, 112 + nod, 100, 40);
      g.fillStyle = who[1]; g.beginPath(); g.ellipse(W / 2, 128 + nod, 40, 48, 0, 0, 7); g.fill();
      g.fillStyle = "#2a2020"; g.fillRect(W / 2 - 18, 118 + nod, 7, 5); g.fillRect(W / 2 + 11, 118 + nod, 7, 5);
      g.fillStyle = "#8a3a3a"; rrect(g, W / 2 - 12, 148 + nod, 24, 4 + talk, 3); g.fill();
      g.fillStyle = "#3b4a63"; rrect(g, W / 2 - 92, 178 + nod, 184, 90, 30); g.fill();
      g.fillStyle = "#4a4a50"; rrect(g, W - 120, H - 124, 100, 66, 6); g.fill();
      g.fillStyle = "#d9b49a"; g.beginPath(); g.arc(W - 70, H - 96, 14, 0, 7); g.fill();
      g.strokeStyle = "#7f85f5"; g.lineWidth = 2; if (Math.sin(t * 1.3) > 0) { rrect(g, 11, 31, W - 22, H - 76, 8); g.stroke(); }
      [["#4b4b52", -60], ["#4b4b52", -20], ["#c4314b", 30]].forEach(function(bt){ g.fillStyle = bt[0]; rrect(g, W / 2 + bt[1], H - 34, bt[0] === "#c4314b" ? 50 : 32, 24, 12); g.fill(); });
    },
    slides:function(g, t){
      g.fillStyle = "#e9e9e9"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#c43e1c"; g.fillRect(0, 0, W, 22);
      var cur = Math.floor(L.k) % 5, cols = ["#E31837", "#2b3038", "#3b6fd8", "#e2ac2f", "#2fb3a3"];
      for (var i = 0; i < 5; i++) {
        var y = 32 + i * 56; g.fillStyle = "#ffffff"; g.fillRect(10, y, 84, 48);
        g.fillStyle = cols[i]; g.fillRect(14, y + 4, 76, 12);
        if (i === cur) { g.strokeStyle = "#c43e1c"; g.lineWidth = 2; g.strokeRect(9, y - 1, 86, 50); }
      }
      g.fillStyle = "#ffffff"; g.fillRect(110, 34, 390, 270);
      g.fillStyle = cols[cur]; g.fillRect(110, 34, 390, 70);
      bar(g, 130, 56, 200, "#ffffff"); bar(g, 130, 72, 120, "rgba(255,255,255,0.7)");
      for (i = 0; i < 4; i++) bar(g, 140, 130 + i * 26, 220 - i * 30, "#b0b0b0");
      g.fillStyle = cols[(cur + 2) % 5]; g.fillRect(390, 130, 90, 90);
    },
    web:function(g, t){
      var img = ownerId === "debbie" ? heatPage(Math.floor(t / 20) % 2 ? "Cadet" : "Convectair") : (L.webImg || (L.webImg = screenTex("web").image));
      g.fillStyle = "#ffffff"; g.fillRect(0, 0, W, H);
      var sy = (Math.sin(t * 0.3) * 0.5 + 0.5) * 60;
      g.drawImage(img, 0, sy, 512, 320 - sy, 0, 0, 512, 320 - sy);
      g.drawImage(img, 0, 190, 512, 130, 0, 320 - sy, 512, 130);
      g.fillStyle = "#1d1d1d"; g.beginPath(); var mx = 200 + Math.sin(t * 0.7) * 120, my = 160 + Math.cos(t * 0.5) * 80; g.moveTo(mx, my); g.lineTo(mx + 10, my + 14); g.lineTo(mx + 3, my + 13); g.closePath(); g.fill();
    },
    base:function(g, t){
      var img = L.baseImg; if (!img) return DRAW.mail(g, t);
      var sy = (Math.sin(t * 0.25) * 0.5 + 0.5) * 40;
      g.drawImage(img, 0, sy, 512, 320 - sy, 0, 0, 512, 320 - sy); g.drawImage(img, 0, 0, 512, sy, 0, 320 - sy, 512, sy);
    },
    /* the computer crashed: a blue screen until IT fixes it */
    bsod:function(g, t){
      g.fillStyle = "#1f5fbf"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#ffffff"; g.textAlign = "left"; g.textBaseline = "alphabetic";
      g.font = "700 64px " + FONT; g.fillText(":(", 36, 104);
      g.font = "600 17px " + FONT; g.fillText("Your PC ran into a problem and needs", 36, 150); g.fillText("to restart.", 36, 172);
      g.font = "14px " + FONT; g.fillText(Math.min(100, Math.floor((t * 7) % 101)) + "% complete", 36, 210);
    },
    /* Plytix will not load: the spinner, then the error */
    down:function(g, t){
      g.fillStyle = "#f4f5f7"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#1f2a44"; g.fillRect(0, 0, W, 34);
      g.fillStyle = "#ffffff"; g.font = "700 15px " + FONT; g.textAlign = "left"; g.textBaseline = "middle"; g.fillText("Plytix", 14, 18);
      var ph = (t % 6) / 6;
      if (ph < 0.55) {
        g.strokeStyle = "#c3c8d2"; g.lineWidth = 6; g.beginPath(); g.arc(W / 2, H / 2 + 10, 22, 0, 7); g.stroke();
        g.strokeStyle = "#3d6fb0"; g.beginPath(); g.arc(W / 2, H / 2 + 10, 22, t * 6, t * 6 + 1.6); g.stroke();
        g.fillStyle = "#6b7280"; g.font = "13px " + FONT; g.textAlign = "center"; g.fillText("Loading...", W / 2, H / 2 + 56);
      } else {
        g.fillStyle = "#d64545"; g.beginPath(); g.arc(W / 2, H / 2 - 10, 20, 0, 7); g.fill();
        g.fillStyle = "#ffffff"; g.font = "700 24px " + FONT; g.textAlign = "center"; g.fillText("!", W / 2, H / 2 - 9);
        g.fillStyle = "#1f2937"; g.font = "700 16px " + FONT; g.fillText("Something went wrong", W / 2, H / 2 + 30);
        g.fillStyle = "#6b7280"; g.font = "12px " + FONT; g.fillText("Please try again in a few minutes", W / 2, H / 2 + 52);
      }
      g.textAlign = "left";
    },
    chat:function(g, t){
      g.fillStyle = "#f5f5f5"; g.fillRect(0, 0, W, H);
      g.fillStyle = "#464775"; g.fillRect(0, 0, 60, H); g.fillStyle = "#ffffff"; g.fillRect(60, 0, 140, H);
      for (var i = 0; i < 8; i++) { g.fillStyle = "#c8c6c4"; g.beginPath(); g.arc(80, 24 + i * 34, 10, 0, 7); g.fill(); bar(g, 96, 20 + i * 34, 80, i === 1 ? "#323130" : "#a19f9d"); }
      var n = 3 + (Math.floor(L.k) % 5);
      for (i = 0; i < n; i++) {
        var me = i % 2 === 1, y = 30 + i * 42, w = 120 + ((i * 53) % 150);
        g.fillStyle = me ? "#e8ebfa" : "#ffffff"; rrect(g, me ? W - 20 - w : 214, y, w, 30, 8); g.fill();
        bar(g, (me ? W - 10 - w : 224), y + 12, w - 22, "#8a8886");
      }
    }
  };
  L.key = "scr" + seed;
  L.tick = function(t, dt){
    /* each activity lasts a good while: about a minute to two and a half, from a world schedule (the same on every screen) */
    var k = gridAt(L.key, t, 105, 0.6);
    if (k !== L.seg) {
      L.seg = k; L.t0 = gridStart(L.key, k, 105, 0.6);
      var r = wrng(L.key, k, 1), m = r() < 0.14 ? "call1" : pool[Math.floor(r() * pool.length)];
      /* what is on the screen matches what they were working on when it came up */
      var gm = ownerId && BY[ownerId] ? goalModeAt(BY[ownerId], L.t0 / 3600) : null;
      if (gm && r() < 0.5) m = gm;
      if (DAY.eom && r() < 0.3) m = r() < 0.5 ? "report" : "dash";
      var rp = wrng(L.key, k - 1, 1); rp();
      if (m === pool[Math.floor(rp() * pool.length)]) m = pool[(pool.indexOf(m) + 1) % pool.length];
      L.mode = m; L.peer = Math.floor(r() * PEERS.length);
    }
    L.k = Math.max(0, t - L.t0) * (L.mode === "mail" ? 0.35 : L.mode === "slides" ? 0.12 : 0.5);
    if (SCREEN_FORCE && DRAW[SCREEN_FORCE]) L.mode = SCREEN_FORCE;
    else if (SCREEN_FORCE === "all") { var dk = Object.keys(DRAW); L.mode = dk[Math.floor(t / 1.5) % dk.length]; }
    /* a broken drawing never takes the office down: fall back to the inbox */
    var inTeam = ownerId === "_team";
    try { (DRAW[inTeam ? "team" : ownerId === "_bsod" ? "bsod" : typeof PLYTIX !== "undefined" && typeof ITFIX !== "undefined" && ITFIX.cur && ITFIX.cur.bsod && ownerId === ITFIX.cur.v.id ? "bsod" : typeof PLYTIX !== "undefined" && PLYTIX.on && ownerId && PLYTIX_TEAM[ownerId] ? "down" : L.mode] || DRAW.mail)(L.g, t); } catch (e) { console.warn("screen " + L.mode, e); L.mode = "mail"; }
    L.tex.needsUpdate = true;
  };
  L.tick(0, 0);
  return L;
}
/* ?screen=dash shows one activity on every screen, for checking */
var SCREEN_FORCE = (/[?&]screen=(\w+)/.exec(location.search || "") || [])[1];
/* everything that runs on power (wall screens, the photo TV, the wall clock, the lit Dimplex sign): a power cut turns
   them off; "keep" is how much stays visible (the sign is printed, it just stops glowing) */
function elecReg(m, keep, base){ (elecReg.list || (elecReg.list = [])).push({ m:m, c:m.color ? m.color.clone() : null, e:m.emissiveIntensity, keep:keep || 0, base:base }); }
function elecApply(bk){
  if (!elecReg.list || bk === elecApply.at) return;
  elecApply.at = bk;
  elecReg.list.forEach(function(x){ var k = 1 - (1 - x.keep) * bk; if (x.base) x.m.color.setScalar(x.base() * k); else if (x.c) x.m.color.copy(x.c).multiplyScalar(k); if (x.e !== undefined) x.m.emissiveIntensity = x.e * k; });
}
function registerScreen(scr, kind, parent){ scr.userData.kind = kind; LIVE_SCREENS.push({ m:scr, kind:kind, desk:parent, base:scr.material.map }); }
var TEAM_SCREEN = null, RESTART_SCREEN = null, BSOD_SCREEN = null;
window.__scr = function(id){ return { all:LIVE_SCREENS.length, mine:LIVE_SCREENS.filter(function(s){ return s.owner && s.owner.id === id; }).map(function(s){ return s.kind + ":" + (BSOD_SCREEN && s.m.material.map === BSOD_SCREEN.tex) + ":" + (BSOD_SCREEN ? BSOD_SCREEN.mode : "-"); }) }; };
/* black screen with the spinning dots: "Restarting", then the updates crawl to 100%, then the sign in screen */
function restartScreen(){
  var L = liveCanvas(512, 320);
  L.draw = function(t, k){
    var g = L.g, W = 512, H = 320;
    if (k < 0.92) {
      g.fillStyle = k < 0.2 ? "#000000" : "#0b3a7a"; g.fillRect(0, 0, W, H);
      /* the ring of dots chasing each other */
      for (var i = 0; i < 5; i++) {
        var a = t * 4.2 - i * 0.42 - Math.sin(t * 2.1) * 0.6;
        g.fillStyle = "rgba(255,255,255," + (1 - i * 0.15) + ")";
        g.beginPath(); g.arc(W / 2 + Math.cos(a) * 22, 118 + Math.sin(a) * 22, 3.2, 0, 7); g.fill();
      }
      g.fillStyle = "#ffffff"; g.textAlign = "center"; g.textBaseline = "middle";
      if (k < 0.2) { g.font = "500 20px " + FONT; g.fillText("Restarting", W / 2, 185); }
      else {
        var pc = Math.min(100, Math.round(Math.pow((k - 0.2) / 0.72, 1.8) * 100));
        g.font = "500 18px " + FONT; g.fillText("Working on updates  " + pc + "%", W / 2, 180);
        g.font = "400 13px " + FONT; g.fillText("Don't turn off your computer", W / 2, 206);
      }
    } else {
      /* back: the sign in screen for a moment */
      var gr = g.createLinearGradient(0, 0, W, H); gr.addColorStop(0, "#1d3f6e"); gr.addColorStop(1, "#4a7fb5"); g.fillStyle = gr; g.fillRect(0, 0, W, H);
      g.fillStyle = "rgba(255,255,255,0.85)"; g.beginPath(); g.arc(W / 2, 120, 30, 0, 7); g.fill();
      g.fillStyle = "#ffffff"; g.textAlign = "center"; g.textBaseline = "middle"; g.font = "500 16px " + FONT; g.fillText("Welcome", W / 2, 180);
    }
    g.textAlign = "left";
    L.tex.needsUpdate = true;
  };
  L.draw(0, 0);
  return L;
}
function screensTick(t, dt){
  if (!screensTick.ready) {
    screensTick.ready = true;
    LIVE_SCREENS.forEach(function(s){
      s.owner = PEOPLE.find(function(q){ return q.deskGroup === s.desk; }) || null;
      if (s.kind === "code") { s.map = codeSheet(); s.m.material.map = s.map; s.scroll = 1 - 320 / 1280; s.to = s.scroll; }
      else if (s.kind === "chat") { s.live = chatScreen(LIVE_SCREENS.indexOf(s)); s.m.material.map = s.live.tex; }
      else if (s.kind === "swatch" && s.owner && s.owner.id === "olivia") { s.live = photoScreen(); s.m.material.map = s.live.tex; (window.__olivia = window.__olivia || []).push(s.live); }
      else if (s.kind !== "off") {
        var pool = (ACT_POOLS[s.owner ? s.owner.id : "_"] || ACT_POOLS._).slice();
        if ((s.kind !== "web" || (s.owner && s.owner.id === "debbie")) && s.kind !== "chat") pool.push("base", "base");
        s.live = activityScreen(pool, LIVE_SCREENS.indexOf(s) * 31 + 7, s.owner && s.owner.id === "debbie" && s.kind === "web" ? heatPage("Convectair") : s.base && s.base.image, s.owner && s.owner.id);
        s.m.material.map = s.live.tex;
      }
      s.m.material.needsUpdate = true;
    });
  }
  /* Friday team call: every screen of everyone in the call shows Teams, then goes back to what it had */
  var anyCall = false;
  for (var i = 0; i < LIVE_SCREENS.length; i++) {
    var s = LIVE_SCREENS[i], p = s.owner;
    if (p && p.state === "sit" && p.act && p.act.n === "vcall") {
      anyCall = true;
      if (!TEAM_SCREEN) TEAM_SCREEN = activityScreen(["team"], 991, null, "_team");
      if (s.m.material.map !== TEAM_SCREEN.tex) { if (!s.prevMap) s.prevMap = s.m.material.map; s.m.material.map = TEAM_SCREEN.tex; s.m.material.needsUpdate = true; }
      continue;
    } else if (s.prevMap) { s.m.material.map = s.prevMap; s.prevMap = null; s.m.material.needsUpdate = true; }
    /* a crashed computer: every screen of that person shows the blue screen until IT fixes it */
    if (p && typeof ITFIX !== "undefined" && ITFIX.cur && ITFIX.cur.bsod && ITFIX.cur.v === p) {
      if (!BSOD_SCREEN) BSOD_SCREEN = activityScreen(["bsod"], 992, null, "_bsod");
      if (s.m.material.map !== BSOD_SCREEN.tex) { if (!s.bsPrev) s.bsPrev = s.m.material.map; s.m.material.map = BSOD_SCREEN.tex; s.m.material.needsUpdate = true; }
      if ((frameNo + i) % 7 === 0) BSOD_SCREEN.tick(t, dt * 7);
      continue;
    } else if (s.bsPrev) { s.m.material.map = s.bsPrev; s.bsPrev = null; s.m.material.needsUpdate = true; }
    if (p && p.restartUntil && t < p.restartUntil) {
      if (!RESTART_SCREEN) RESTART_SCREEN = restartScreen();
      if (s.m.material.map !== RESTART_SCREEN.tex) { if (!s.rsPrev) s.rsPrev = s.m.material.map; s.m.material.map = RESTART_SCREEN.tex; s.m.material.needsUpdate = true; }
      if ((frameNo + i) % 4 === 0) RESTART_SCREEN.draw(t, clamp((t - p.restartT0) / (p.restartUntil - p.restartT0), 0, 1));
      continue;
    } else if (s.rsPrev) { s.m.material.map = s.rsPrev; s.rsPrev = null; s.m.material.needsUpdate = true; }
    var active = p && p.state === "sit" && !(p.trip && p.trip.kind === "home") && !lunchNow(p);
    if (!active || !s.m.visible) continue;
    if (s.map) {
      /* code scrolls slowly while they write, and jumps to another part of the file now and then (a world schedule) */
      var ck = "code" + i, cg = gridAt(ck, t, 8, 0.8), cs = gridStart(ck, cg, 8, 0.8), CMAX = 1 - 320 / 1280;
      var cAt = function(kk, tt){ return clamp(CMAX * wrng(ck, kk, 1)() - 0.004 * Math.max(0, tt - gridStart(ck, kk, 8, 0.8)), 0, CMAX); };
      s.scroll = lerp(cAt(cg - 1, cs), cAt(cg, t), ease((t - cs) / 1.0));
      s.map.offset.y = s.scroll;
    } else if (s.live) {
      if ((frameNo + i) % 7 === 0) s.live.tick(t, dt * 7);
    } else if (s.alts) {
      var tx = s.alts[s.cur];
      tx.offset.y = 0.07 + 0.07 * Math.sin(t * 0.25 + i);
      var ak = gridAt("alts" + i, t, 20, 0.6) % s.alts.length; if (ak < 0) ak += s.alts.length;
      if (ak !== s.cur) { s.cur = ak; s.m.material.map = s.alts[s.cur]; }
    }
  }
  if (anyCall && frameNo % 4 === 0) TEAM_SCREEN.tick(t, dt * 4);
}
/* soft contact shadow decal, shared by chairs and desks */
var aoTex = canvasTex(128, 128, function(g, w, h){
  var gr = g.createRadialGradient(w / 2, h / 2, 2, w / 2, h / 2, w / 2);
  gr.addColorStop(0, "rgba(0,0,0,0.55)"); gr.addColorStop(0.55, "rgba(0,0,0,0.22)"); gr.addColorStop(1, "rgba(0,0,0,0)");
  g.fillStyle = gr; g.fillRect(0, 0, w, h);
});
var aoMat = new T.MeshBasicMaterial({ map:aoTex, transparent:true, depthWrite:false, opacity:0.75 });
function aoDecal(parent, x, z, sx, sz){
  var m = new T.Mesh(G.plane, aoMat);
  m.rotation.x = -Math.PI / 2; m.scale.set(sx, sz, 1); m.position.set(x, 0.004, z);
  m.renderOrder = 1;
  parent.add(m);
  return m;
}

/* ergonomic office chair: 5-star base with casters, gas lift, cushioned seat, curved backrest, armrests */
var chairMesh = M("#2f343b", { roughness:0.92 }), chairFrame = M("#1d2025", { roughness:0.45, metalness:0.35 }), chrome = M("#b9bfc6", { roughness:0.25, metalness:0.85 });
function chair(parent, x, z){
  var g = new T.Group(); g.position.set(x, 0, z); parent.add(g);
  aoDecal(g, 0, 0.02, 0.85, 0.85);
  for (var i = 0; i < 5; i++) {
    var a = i * Math.PI * 2 / 5;
    var leg = add(G.box, chairFrame, 0.045, 0.035, 0.3, Math.sin(a) * 0.15, 0.075, Math.cos(a) * 0.15, g, false);
    leg.rotation.y = a;
    add(G.sph, chairFrame, 0.03, 0.03, 0.03, Math.sin(a) * 0.29, 0.03, Math.cos(a) * 0.29, g, false);
  }
  add(G.cyl, chairFrame, 0.05, 0.06, 0.05, 0, 0.1, 0, g, false);
  add(G.cyl, chrome, 0.022, 0.26, 0.022, 0, 0.25, 0, g, false);
  add(G.cyl, chairFrame, 0.12, 0.04, 0.12, 0, 0.39, 0.02, g, false);
  add(G.cyl, chairFrame, 0.2, 0.03, 0.2, 0, 0.42, 0.03, g);
  add(G.sph, chairMesh, 0.25, 0.05, 0.235, 0, 0.45, 0.03, g);
  add(G.box, chairFrame, 0.05, 0.36, 0.035, 0, 0.6, 0.29, g, false).rotation.x = -0.12;
  var back = add(G.sph, chairMesh, 0.235, 0.27, 0.05, 0, 0.86, 0.31, g);
  back.rotation.x = -0.1;
  add(G.sph, chairMesh, 0.17, 0.05, 0.035, 0, 0.66, 0.29, g, false);
  [-1, 1].forEach(function(s){
    add(G.box, chairFrame, 0.025, 0.2, 0.03, s * 0.25, 0.55, 0.08, g, false);
    add(G.sph, chairFrame, 0.035, 0.018, 0.13, s * 0.25, 0.66, 0.05, g);
  });
  return g;
}
function plant(x, z, s){
  var g = new T.Group(); g.position.set(x, 0, z); g.scale.setScalar(s || 1); scene.add(g);
  aoDecal(g, 0, 0, 0.7, 0.7);
  add(G.cyl, M("#ece7df", { roughness:0.8 }), 0.2, 0.42, 0.2, 0, 0.21, 0, g);
  add(G.cyl, M("#4a3a2c"), 0.18, 0.02, 0.18, 0, 0.42, 0, g, false);
  var r = seeded(Math.floor((x + 20) * 31 + (z + 40) * 7)), greens = ["#3f7d4a","#4f9259","#2f6a3c","#5a9e63"];
  for (var i = 0; i < 9; i++) {
    var a = r() * Math.PI * 2, d = 0.05 + r() * 0.16, hy = 0.6 + r() * 0.75;
    var leaf = add(G.lowSph, M(greens[i % 4], { roughness:0.75, flatShading:true }), 0.14, 0.28 + r() * 0.12, 0.07, Math.cos(a) * d, hy, Math.sin(a) * d, g);
    leaf.rotation.set(r() - 0.5, a, (r() - 0.5) * 0.9);
  }
  return g;
}
/* keyboard: slim dark aluminium body with printed keycaps on top; mouse: rounded shell on a pad */
var KB = null;
function kbParts(){
  if (KB) return KB;
  var c = document.createElement("canvas"); c.width = 512; c.height = 160; var g = c.getContext("2d");
  g.fillStyle = "#2a2e35"; g.fillRect(0, 0, 512, 160);
  var rows = [[15, 1], [14, 1.5], [13, 1.8], [12, 2.3]], u = 512 / 15.6, y = 8;
  rows.forEach(function(rw){
    var x = 6, n = rw[0];
    for (var i = 0; i < n; i++) {
      var kw = (i === 0 || i === n - 1) ? u * rw[1] : u; if (rw[1] > 1 && i === n - 1) kw = 512 - 6 - x;
      g.fillStyle = "#454b55"; rrect(g, x + 1.5, y + 1.5, kw - 3, u - 3, 4); g.fill();
      g.fillStyle = "#525965"; rrect(g, x + 3, y + 2.5, kw - 6, u - 8, 3); g.fill();
      x += kw;
    }
    y += u;
  });
  var bx = 6 + u * 3.5; g.fillStyle = "#454b55"; rrect(g, bx + 1.5, y + 1.5, u * 6.5 - 3, 160 - y - 10, 4); g.fill();
  g.fillStyle = "#525965"; rrect(g, bx + 3, y + 2.5, u * 6.5 - 6, 160 - y - 15, 3); g.fill();
  var tx = new T.CanvasTexture(c); tx.colorSpace = T.SRGBColorSpace; tx.anisotropy = maxAniso;
  KB = { body:M("#1f2329", { roughness:0.45, metalness:0.35 }), top:new T.MeshStandardMaterial({ map:tx, roughness:0.7 }),
         pad:M("#2b2f36", { roughness:0.95 }), mouse:M("#e9eaec", { roughness:0.35 }), btn:M("#cfd2d6", { roughness:0.4 }) };
  return KB;
}
function deskKeyboard(g, x, z){
  var P = kbParts();
  add(G.box, P.body, 0.44, 0.014, 0.145, x, 0.769, z, g, false);
  var top = add(G.plane, P.top, 0.425, 0.13, 1, x, 0.7765, z, g, false); top.rotation.x = -Math.PI / 2;
}
function deskMouse(g, x, z){
  var P = kbParts();
  add(G.box, P.pad, 0.15, 0.003, 0.17, x, 0.7635, z, g, false);
  var m = new T.Group(); m.position.set(x, 0.765, z + 0.005); g.add(m);
  add(G.hcap2, P.mouse, 0.032, 0.022, 0.052, 0, 0, 0, m, false);
  add(G.box, P.btn, 0.002, 0.004, 0.025, 0, 0.02, -0.025, m, false);
  m.traverse(function(o){ o.userData.dyn = true; });
  m.userData.base = m.position.clone();
  return m;
}
/* Luis always has his bag hanging on the back of his chair */
function chairBag(c){
  var bag = new T.Group(); bag.position.set(0.03, 0.66, 0.4); bag.rotation.set(0.12, 0, 0.05); c.add(bag);
  var cloth = M("#2f3a33", { roughness:0.9 }), dark = M("#1f2621", { roughness:0.85 }), buckle = M("#b8b2a4", { roughness:0.35, metalness:0.6 });
  add(G.box, cloth, 0.3, 0.24, 0.09, 0, 0, 0, bag);
  add(G.box, dark, 0.305, 0.14, 0.012, 0, 0.055, 0.048, bag, false);
  add(G.box, buckle, 0.03, 0.02, 0.006, 0, -0.012, 0.056, bag, false);
  [-1, 1].forEach(function(s){
    var st = add(G.box, dark, 0.03, 0.34, 0.012, s * 0.12, 0.27, -0.035, bag, false);
    st.rotation.x = -0.32; st.rotation.z = -s * 0.12;
  });
  add(G.box, dark, 0.27, 0.012, 0.09, 0, 0.43, -0.1, bag, false);
}
var BINS = [];
function desk(p){
  var g = new T.Group(); g.position.set(p.side * 1.6, 0, p.z); g.rotation.y = -p.side * Math.PI / 2; scene.add(g);
  aoDecal(g, 0, -0.78, 1.9, 1.0);
  /* standing desk: the top and everything on it sit on a lift that rises; the legs telescope */
  var outer = g; g = new T.Group(); g.userData.lift = true; outer.add(g); p.deskOuter = outer;
  var frameIn = new T.Group(), frameOut = new T.Group(); g.add(frameIn); outer.add(frameOut);
  add(G.box, deskTop, 1.7, 0.045, 0.82, 0, 0.74, -0.78, frameIn);
  add(G.box, M("#d9d6cf", { roughness:0.6 }), 1.7, 0.012, 0.82, 0, 0.712, -0.78, frameIn, false);
  [[-0.8,-0.42],[0.8,-0.42],[-0.8,-1.14],[0.8,-1.14]].forEach(function(q){
    add(G.box, metalDark, 0.05, 0.56, 0.05, q[0], 0.28, q[1], frameOut, false);
    add(G.box, metalDark, 0.036, 0.54, 0.036, q[0], 0.45, q[1], frameIn, false);
  });
  add(G.box, metalDark, 1.56, 0.3, 0.02, 0, 0.52, -1.16, frameIn, false);
  mergeStatic(frameIn); mergeStatic(frameOut);
  /* Luis types on the laptop itself (no separate keyboard), mouse to its right */
  /* keyboard and mouse close to the front edge, where the hands of someone sitting in the chair land */
  if (p.id !== "luis") deskKeyboard(g, 0, -0.44);
  p.mouseM = deskMouse(g, p.id === "luis" ? 0.3 : 0.32, -0.44);
  p.cup = add(G.cyl, M(p.side > 0 ? "#ffffff" : "#E31837", { roughness:0.4 }), 0.04, 0.1, 0.04, -0.62, 0.81, -0.5, g);
  lunchProps(p, g);
  p.cup.userData.dyn = true;
  p.chairG = chair(outer, 0, 0.02);
  if (p.id === "luis") chairBag(p.chairG);
  if (p.id) { mergeByMaterial(p.chairG); p.chairG.traverse(function(o){ o.userData.dyn = true; if (o.isMesh) { o.castShadow = true; o.receiveShadow = true; } }); p.chairBase = p.chairG.position.clone(); }
  p.deskGroup = g;
  return g;
}



/* ---------- desks and props ---------- */
PEOPLE.forEach(function(p){ if (!p.guest) desk(p); });
/* the one office waste bin, against the back wall under the logo (the paper basketball aims at it) */
(function(){ var P = new V3(0, 0, -3.7), bin = new T.Group(); bin.position.copy(P); scene.add(bin);
  add(G.cyl, M("#5d6168", { roughness:0.6 }), 0.14, 0.34, 0.14, 0, 0.17, 0, bin);
  add(G.cyl, M("#1f2125", { roughness:0.9 }), 0.122, 0.004, 0.122, 0, 0.339, 0, bin, false);
  BINS.push({ pos:P, owner:null }); })();
/* the empty desk at the entrance, right side */
var emptyDesk = { side:1, z:4.5 };
desk(emptyDesk);
emptyDesk.chairG.rotation.y = 0.45;
emptyDesk.chairG.position.set(0.15, 0, 0.22);
/* ---------- the GOAT Trophy: the real prize of the missions tournament (gold goat, crown, aviators, chain, on a
   plaque base). It sits on the desk of whoever is first on the missions table this morning; click it for the photo */
var GOAT = { g:null, hit:null, on:null };
(function(){
  var gold = new T.MeshStandardMaterial({ color:0xd9a634, metalness:0.9, roughness:0.3 });
  var goldDk = new T.MeshStandardMaterial({ color:0xa9781c, metalness:0.85, roughness:0.4 });
  var black = new T.MeshStandardMaterial({ color:0x0c0c0e, metalness:0.3, roughness:0.08 });
  var g = new T.Group(), m;
  function mesh(geo, mat, x, y, z, sx, sy, sz){ var o = new T.Mesh(geo, mat); o.position.set(x, y, z); o.scale.set(sx || 1, sy || 1, sz || 1); o.castShadow = true; g.add(o); return o; }
  function limb(a, b, r, mat){ var d = new V3().subVectors(b, a), o = new T.Mesh(new T.CylinderGeometry(r, r, d.length(), 10), mat); o.position.copy(a).addScaledVector(d, 0.5); o.quaternion.setFromUnitVectors(new V3(0, 1, 0), d.normalize()); o.castShadow = true; g.add(o); return o; }
  var sph = new T.SphereGeometry(1, 20, 14);
  /* base with the plaque */
  mesh(new T.BoxGeometry(0.42, 0.19, 0.3), gold, 0, 0.095, 0);
  var cv = document.createElement("canvas"); cv.width = 512; cv.height = 160; var c = cv.getContext("2d");
  c.fillStyle = "#c99a2e"; c.fillRect(0, 0, 512, 160); c.strokeStyle = "#8a6414"; c.lineWidth = 6; c.strokeRect(8, 8, 496, 144);
  c.fillStyle = "#6e4f0f"; c.textAlign = "center"; c.font = "800 62px Arial, sans-serif"; c.fillText("THE G.O.A.T.", 256, 80); c.font = "700 34px Arial, sans-serif"; c.fillText("GREATEST OF ALL TIME", 256, 128);
  var tex = new T.CanvasTexture(cv); tex.colorSpace = T.SRGBColorSpace; tex.anisotropy = 4;
  m = new T.Mesh(new T.PlaneGeometry(0.37, 0.115), new T.MeshStandardMaterial({ map:tex, metalness:0.6, roughness:0.45 })); m.position.set(0, 0.09, 0.1505); g.add(m);
  /* legs, hooves, body */
  [-1, 1].forEach(function(s){
    mesh(new T.CylinderGeometry(0.05, 0.055, 0.035, 12), goldDk, s * 0.065, 0.207, 0.01);
    limb(new V3(s * 0.065, 0.22, 0.01), new V3(s * 0.07, 0.36, 0), 0.042, gold);
  });
  mesh(sph, gold, 0, 0.45, 0, 0.15, 0.165, 0.125);
  /* hands on the hips */
  [-1, 1].forEach(function(s){
    var sh = new V3(s * 0.12, 0.555, 0), el = new V3(s * 0.215, 0.455, -0.01), hp = new V3(s * 0.135, 0.4, 0.02);
    limb(sh, el, 0.034, gold); limb(el, hp, 0.03, gold); mesh(sph, goldDk, hp.x, hp.y, hp.z, 0.035, 0.03, 0.035);
  });
  /* neck, head, snout, smile, beard */
  mesh(new T.CylinderGeometry(0.07, 0.085, 0.09, 12), gold, 0, 0.6, 0);
  mesh(sph, gold, 0, 0.745, 0, 0.165, 0.16, 0.15);
  mesh(sph, gold, 0, 0.685, 0.1, 0.095, 0.075, 0.08);
  m = new T.Mesh(new T.TorusGeometry(0.045, 0.007, 6, 16, Math.PI * 0.8), goldDk); m.position.set(0, 0.68, 0.172); m.rotation.set(-0.3, 0, Math.PI * 1.1); g.add(m);
  m = mesh(new T.ConeGeometry(0.03, 0.1, 10), goldDk, 0.035, 0.6, 0.12); m.rotation.set(Math.PI + 0.2, 0, -0.15);
  /* ears out to the sides, one horn at the back */
  [-1, 1].forEach(function(s){ m = mesh(sph, gold, s * 0.22, 0.765, -0.02, 0.12, 0.045, 0.07); m.rotation.z = s * -0.3; });
  m = mesh(new T.ConeGeometry(0.035, 0.13, 10), goldDk, 0.07, 0.9, -0.07); m.rotation.set(-0.6, 0, -0.2);
  /* the chain and the GOAT tag */
  m = new T.Mesh(new T.TorusGeometry(0.105, 0.014, 6, 28), goldDk); m.position.set(0, 0.555, 0.035); m.rotation.x = -1.15; m.castShadow = true; g.add(m);
  mesh(new T.BoxGeometry(0.085, 0.05, 0.015), goldDk, 0.025, 0.49, 0.13);
  /* aviators */
  [-1, 1].forEach(function(s){ m = mesh(new T.CylinderGeometry(0.06, 0.06, 0.018, 18), black, s * 0.072, 0.765, 0.135, 1.1, 1, 0.85); m.rotation.set(Math.PI / 2, s * 0.32, 0); });
  mesh(new T.BoxGeometry(0.05, 0.012, 0.012), black, 0, 0.79, 0.16);
  /* the crown, tilted on the head */
  var cr = new T.Group(); cr.position.set(-0.07, 0.905, 0); cr.rotation.z = 0.32; g.add(cr);
  m = new T.Mesh(new T.CylinderGeometry(0.105, 0.09, 0.06, 20, 1, true), new T.MeshStandardMaterial({ color:0xd9a634, metalness:0.9, roughness:0.3, side:T.DoubleSide })); m.castShadow = true; cr.add(m);
  for (var i = 0; i < 6; i++) {
    var a = i / 6 * Math.PI * 2, px = Math.sin(a) * 0.1, pz = Math.cos(a) * 0.1;
    var pt = new T.Mesh(new T.ConeGeometry(0.022, 0.07, 8), gold); pt.position.set(px, 0.065, pz); cr.add(pt);
    var bl = new T.Mesh(sph, gold); bl.scale.setScalar(0.017); bl.position.set(px, 0.105, pz); cr.add(bl);
  }
  /* the real one is 5 in tall; here a bit bigger so it reads on the desk */
  g.scale.setScalar(0.27);
  /* about 40 parts become one draw call per material */
  mergeByMaterial(g);
  g.traverse(function(o){ o.userData.dyn = true; if (o.isMesh) o.castShadow = true; });
  var hit = new T.Mesh(new T.BoxGeometry(0.5, 1.05, 0.4), new T.MeshBasicMaterial({ visible:false })); hit.position.y = 0.5; g.add(hit);
  g.visible = false; GOAT.g = g; GOAT.hit = hit;
})();
/* the missions champion keeps the GOAT Trophy on the desk (a remote champion: it waits on the empty desk by the entrance) */
function goatLeader(){ return FINAL.table.length ? FINAL.table[0] : null; }
function goatPlace(){
  /* the leader is checked twice a second, not every frame */
  var now = performance.now();
  if (GOAT.chk && now - GOAT.chk < 500) return;
  GOAT.chk = now;
  var L = goatLeader(), p = L && BY[L.id], dg = p && p.deskGroup ? p.deskGroup : L ? emptyDesk.deskGroup : null;
  if (dg === GOAT.on) return;
  GOAT.on = dg;
  if (!dg) { GOAT.g.visible = false; return; }
  dg.add(GOAT.g);
  /* the front corner closest to the usual camera (next to the cup), where it reads best */
  var sd = p && p.deskGroup ? p.side : 1;
  if (dg === emptyDesk.deskGroup) GOAT.g.position.set(0, 0.7625, -0.75); else GOAT.g.position.set(sd * 0.76, 0.7625, -0.47);
  GOAT.g.rotation.y = sd * 0.45;
  GOAT.g.visible = true;
}

/* desk props */
var dg = BY.luis.deskGroup;
function laptop(parent, x, z, kind, ry){
  var g = new T.Group(); g.position.set(x, 0.765, z); g.rotation.y = ry || 0; parent.add(g);
  add(G.box, alu, 0.36, 0.014, 0.25, 0, 0, 0, g, false);
  add(G.box, M("#2a2d33", { roughness:0.6 }), 0.3, 0.002, 0.1, 0, 0.008, 0.03, g, false);
  var lid = new T.Group(); lid.position.set(0, 0.008, -0.125); lid.rotation.x = -0.28; g.add(lid);
  add(G.box, alu, 0.36, 0.235, 0.01, 0, 0.117, 0, lid, false);
  var scr = new T.Mesh(plane1, new T.MeshBasicMaterial({ map:screenTex(kind), toneMapped:false }));
  scr.scale.set(0.33, 0.205, 1); scr.position.set(0, 0.117, 0.006); lid.add(scr);
  scr.userData.dyn = true; (parent.userData.screens = parent.userData.screens || []).push(scr);
  registerScreen(scr, kind, parent);
  return g;
}
/* Luis: two external monitors and his laptop */
/* his real setup: laptop in front of him, one monitor raised right behind it, the other monitor to the right */
laptop(dg, 0, -0.6, "code", 0);
/* his notebook: comes out of the bag now and then, he writes in it, then puts it away */
(function(){
  var nb = new T.Group(); nb.position.set(0.25, 0.7625, -0.48); nb.rotation.y = -0.3; nb.visible = false; dg.add(nb);
  add(G.box, M("#1f2a3a", { roughness:0.7 }), 0.15, 0.014, 0.21, 0, 0.007, 0, nb, false);
  add(G.box, M("#f4f1e8", { roughness:0.9 }), 0.138, 0.004, 0.2, 0.004, 0.0155, 0, nb, false);
  var lines = canvasTex(64, 96, function(g, w, h){ g.fillStyle = "#f4f1e8"; g.fillRect(0, 0, w, h); g.strokeStyle = "#c9d4e2"; g.lineWidth = 1; for (var y = 10; y < h; y += 7) { g.beginPath(); g.moveTo(4, y); g.lineTo(w - 4, y); g.stroke(); } g.strokeStyle = "#3a4a66"; g.lineWidth = 1.4; for (y = 10; y < 60; y += 7) { g.beginPath(); g.moveTo(6, y - 1); for (var x = 6; x < 20 + (y * 7) % 34; x += 4) g.lineTo(x, y - 1 - ((x * 3 + y) % 3)); g.stroke(); } });
  var pg = new T.Mesh(G.plane, new T.MeshStandardMaterial({ map:lines, roughness:0.9 })); pg.rotation.x = -Math.PI / 2; pg.scale.set(0.13, 0.19, 1); pg.position.set(0.004, 0.0181, 0); nb.add(pg);
  add(G.box, M("#c9a227", { roughness:0.4, metalness:0.6 }), 0.004, 0.016, 0.21, -0.073, 0.008, 0, nb, false);
  var pen = new T.Group(); pen.visible = false; scene.add(pen);
  add(G.cyl, M("#14161a", { roughness:0.35 }), 0.0045, 0.13, 0.0045, 0, 0, 0, pen, false);
  add(G.cyl, M("#c9a227", { roughness:0.3, metalness:0.7 }), 0.0047, 0.012, 0.0047, 0, 0.06, 0, pen, false);
  /* moving props: keep them out of the static merge */
  nb.traverse(function(o){ o.userData.dyn = true; }); pen.traverse(function(o){ o.userData.dyn = true; });
  BY.luis.notebook = nb; BY.luis.pen = pen;
})();
monitor(dg, 0, -1.02, 0.56, 0.34, "code", 0).position.y += 0.1;
monitor(dg, 0.6, -0.98, 0.56, 0.34, "chat", -0.22);
/* Debbie: two external monitors and a laptop */
monitor(BY.debbie.deskGroup, -0.5, -1.0, 0.56, 0.34, "sheet", 0.18);
monitor(BY.debbie.deskGroup, 0.08, -1.0, 0.56, 0.34, "web", -0.12);
laptop(BY.debbie.deskGroup, 0.58, -0.5, "sheet", -0.25);
/* Stephanie: two external monitors, a laptop and her desk fireplace */
monitor(BY.stephanie.deskGroup, -0.55, -1.0, 0.52, 0.32, "fire", 0.18);
monitor(BY.stephanie.deskGroup, 0.0, -1.0, 0.52, 0.32, "web", -0.08);
laptop(BY.stephanie.deskGroup, 0.5, -0.47, "fire", -0.3);
/* Olivia: one large monitor and a laptop, both in image editing */
monitor(BY.olivia.deskGroup, -0.2, -1.0, 0.9, 0.5, "swatch", 0.05);
laptop(BY.olivia.deskGroup, 0.58, -0.5, "swatch", -0.25);
monitor(BY.erica.deskGroup, 0, -1.0, 0.64, 0.38, "cal", 0);
monitor(BY.allyson.deskGroup, 0, -1.0, 0.64, 0.38, "cal2", 0);
monitor(emptyDesk.deskGroup, 0, -1.0, 0.64, 0.38, "off", 0);
if (MARISSA_IN) { monitor(BY.marissa.deskGroup, -0.3, -1.0, 0.56, 0.34, "swatch", 0.12); monitor(BY.marissa.deskGroup, 0.28, -1.0, 0.56, 0.34, "web", -0.12); }
(function(){
  var g = new T.Group(); g.position.set(0.05, 0.765, -0.72); BY.carla.deskGroup.add(g);
  add(G.box, alu, 0.4, 0.015, 0.28, 0, 0, 0, g, false);
  var lid = new T.Group(); lid.position.set(0, 0.008, -0.14); lid.rotation.x = -0.25; g.add(lid);
  add(G.box, alu, 0.4, 0.26, 0.012, 0, 0.13, 0, lid, false);
  var scr = new T.Mesh(plane1, new T.MeshBasicMaterial({ map:screenTex("tasks"), toneMapped:false }));
  scr.scale.set(0.37, 0.23, 1); scr.position.set(0, 0.13, 0.007); lid.add(scr);
  scr.userData.dyn = true; (BY.carla.deskGroup.userData.screens = BY.carla.deskGroup.userData.screens || []).push(scr);
  var pl = new T.Group(); pl.position.set(-0.55, 0.76, -0.95); pl.scale.setScalar(0.45); BY.carla.deskGroup.add(pl);
  add(G.cyl, M("#f2c64d"), 0.18, 0.3, 0.18, 0, 0.15, 0, pl);
  for (var i = 0; i < 6; i++) { var lf = add(G.lowSph, M("#4f9259", { flatShading:true }), 0.12, 0.3, 0.06, Math.cos(i) * 0.08, 0.45, Math.sin(i) * 0.08, pl); lf.rotation.set(0.3, i, 0.4); }
})();

/* Stephanie: small electric fireplace on her desk */
var flames = [], fireLight;
(function(){
  var g = new T.Group(); g.position.set(0.66, 0.762, -0.9); g.rotation.y = Math.PI / 2; g.scale.setScalar(0.4); BY.stephanie.deskGroup.add(g);
  var white = M("#f4f2ee", { roughness:0.6 });
  add(G.box, white, 1.36, 0.08, 0.42, 0, 0.04, 0, g);
  add(G.box, white, 0.22, 0.86, 0.4, -0.56, 0.47, 0, g);
  add(G.box, white, 0.22, 0.86, 0.4, 0.56, 0.47, 0, g);
  add(G.box, white, 0.92, 0.2, 0.4, 0, 0.8, 0, g);
  add(G.box, M("#e9e5df"), 1.48, 0.07, 0.46, 0, 0.935, 0.01, g);
  add(G.box, M("#111214", { roughness:0.25, metalness:0.2 }), 0.9, 0.62, 0.34, 0, 0.39, -0.02, g);
  add(G.cyl, M("#5a3a24", { roughness:0.9 }), 0.045, 0.6, 0.045, 0, 0.16, 0.04, g, false).rotation.z = Math.PI / 2;
  add(G.cyl, M("#4a2f1e", { roughness:0.9 }), 0.04, 0.5, 0.04, 0.05, 0.2, -0.04, g, false).rotation.z = Math.PI / 2 + 0.15;
  elecReg(add(G.box, new T.MeshBasicMaterial({ color:0xff4a10, toneMapped:false }), 0.72, 0.03, 0.18, 0, 0.12, 0.0, g, false).material, 0.08);
  var fOuter = new T.MeshBasicMaterial({ color:0xff7a22, transparent:true, opacity:0.85, blending:T.AdditiveBlending, depthWrite:false, toneMapped:false });
  var fInner = new T.MeshBasicMaterial({ color:0xffd36b, transparent:true, opacity:0.9, blending:T.AdditiveBlending, depthWrite:false, toneMapped:false });
  elecReg(fOuter); elecReg(fInner);
  for (var i = 0; i < 6; i++) {
    var x = -0.3 + i * 0.12;
    var f = add(G.flame, fOuter, 1, 1, 0.6, x, 0.14, 0.06, g, false);
    var fi = add(G.flame, fInner, 0.55, 0.6, 0.4, x, 0.14, 0.08, g, false);
    flames.push({ m:f, s:1.05 - Math.abs(i - 2.5) * 0.12, o:i * 1.7 }, { m:fi, s:0.62 - Math.abs(i - 2.5) * 0.06, o:i * 1.7 + 0.6 });
  }
  var glass = new T.Mesh(plane1, new T.MeshStandardMaterial({ color:0x222428, roughness:0.05, metalness:0.6, transparent:true, opacity:0.18, depthWrite:false }));
  glass.scale.set(0.9, 0.6, 1); glass.position.set(0, 0.39, 0.155); g.add(glass);
  /* (no point light: the flames are emissive, a real light here cost every pixel on screen) */
})();

/* Debbie: a baseboard heater along the wall below her desk */
var heatStrips = [], heatMotes = [], heatLight;
(function(){
  var z0 = BY.debbie.z;
  var white = M("#f7f7f5", { roughness:0.5 }), grille = M("#c7ccd1", { roughness:0.5, metalness:0.3 });
  var glowMat = new T.MeshStandardMaterial({ color:0x7a2a10, emissive:0xff5a1f, emissiveIntensity:1.2, roughness:0.6 });
  /* (the wall heater that hung here made room for the pumpkin trophy) */
  add(G.box, white, 0.12, 0.2, 1.6, -2.74, 0.12, z0, scene);
  heatStrips.push(add(G.box, glowMat, 0.01, 0.045, 1.45, -2.675, 0.16, z0, scene, false));
  for (var j = 0; j < 5; j++) add(G.box, grille, 0.012, 0.012, 1.45, -2.675, 0.07 + j * 0.022, z0, scene, false);
  /* (no point light, the strip glows by itself) */
})();

/* coffee point just outside the entrance */
/* coffee is out along the cross corridor */
plant(-2.45, 5.8, 0.85); plant(2.45, 5.8, 0.85); plant(MARISSA_IN ? -0.85 : -2.45, -3.7, 0.8); plant(2.45, -3.7, 0.8);

/* Carla: events corner (tabletop roll-up banner, brochure boxes, and the photo TV on the wall) */
(function(){
  var dgc = BY.carla.deskGroup;
  var banTex = canvasTex(128, 320, function(g, w, h){
    g.fillStyle = "#ffffff"; g.fillRect(0, 0, w, h);
    g.fillStyle = "#E31837"; g.fillRect(0, 0, w, 70);
    g.fillStyle = "#ffffff"; g.font = "italic 900 26px " + FONT; g.textAlign = "center"; g.textBaseline = "middle"; g.fillText("Dimplex", w / 2, 36);
    var gr = g.createLinearGradient(0, 110, 0, 240); gr.addColorStop(0, "#2a1d16"); gr.addColorStop(1, "#5b3219");
    g.fillStyle = gr; g.fillRect(12, 100, w - 24, 140);
    g.fillStyle = "#ff8a2a";
    for (var i = 0; i < 5; i++) { g.beginPath(); var fx = 26 + i * 19; g.moveTo(fx - 8, 230); g.quadraticCurveTo(fx, 160, fx + 8, 230); g.fill(); }
    g.fillStyle = "#c3c9cf"; g.fillRect(20, 262, 88, 8); g.fillRect(30, 280, 68, 8);
  });
  var ban = new T.Mesh(G.plane, new T.MeshStandardMaterial({ map:banTex, roughness:0.7 }));
  ban.scale.set(0.2, 0.5, 1); ban.position.set(0.66, 1.03, -0.98); dgc.add(ban);
  add(G.box, M("#2a2d33", { roughness:0.4, metalness:0.4 }), 0.24, 0.03, 0.06, 0.66, 0.78, -0.98, dgc, false);
  var kraft = M("#b98d5c", { roughness:0.9 });
  add(G.box, kraft, 0.42, 0.3, 0.3, 0.5, 0.15, -0.85, dgc);
  add(G.box, kraft, 0.38, 0.26, 0.28, 0.48, 0.43, -0.85, dgc);
  add(G.box, M("#ffffff", { roughness:0.6 }), 0.2, 0.01, 0.14, 0.48, 0.565, -0.85, dgc, false);
})();

/* ---------- wall clock: a digital display with am / pm, redrawn when the minute changes ---------- */
var WALLCLOCK = (function(){
  var c = document.createElement("canvas"); c.width = 512; c.height = 200;
  var tex = new T.CanvasTexture(c); tex.colorSpace = T.SRGBColorSpace; tex.anisotropy = maxAniso;
  var g = new T.Group(); g.position.set(-2.772, 2.45, 1.7); scene.add(g);
  var body = add(G.box, M("#1d2127", { roughness:0.45, metalness:0.3 }), 0.04, 0.23, 0.56, -0.012, 0, 0, g, false); body.userData.dyn = true;
  var face = new T.Mesh(G.plane, new T.MeshBasicMaterial({ map:tex, toneMapped:false }));
  face.scale.set(0.52, 0.2, 1); face.position.x = 0.01; face.rotation.y = Math.PI / 2; face.userData.dyn = true; g.add(face); elecReg(face.material);
  return { c:c, ctx:c.getContext("2d"), tex:tex, last:"" };
})();
function wallClockTick(){
  var d = worldDate(), hh = d.getHours(), mm = d.getMinutes(), col = d.getSeconds() % 2 === 0;
  var key = hh + ":" + mm + (col ? ":" : " ");
  if (key === WALLCLOCK.last) return;
  WALLCLOCK.last = key;
  var g = WALLCLOCK.ctx, w = 512, h = 200;
  g.fillStyle = "#0b0d10"; g.fillRect(0, 0, w, h);
  g.textBaseline = "middle"; g.textAlign = "right";
  g.shadowColor = "rgba(255,60,80,0.8)"; g.shadowBlur = 18; g.fillStyle = "#ff3b4f";
  g.font = "700 132px 'Courier New', monospace";
  var h12 = hh % 12 || 12;
  g.fillText((h12 < 10 ? " " : "") + h12 + (col ? ":" : " ") + (mm < 10 ? "0" : "") + mm, 400, 104);
  g.font = "700 46px " + FONT; g.textAlign = "left";
  g.fillText(hh < 12 ? "AM" : "PM", 412, 76);
  g.shadowBlur = 0; g.fillStyle = "rgba(255,59,79,0.55)"; g.font = "600 26px " + FONT;
  g.fillText(WEEKDAY[DAYQ.day >= 0 ? DAYQ.day : d.getDay()].slice(0, 3).toUpperCase(), 414, 136);
  WALLCLOCK.tex.needsUpdate = true;
}
var clkTime = document.getElementById("clkTime"), clkDay = document.getElementById("clkDay");
function clockTick(){
  var d = DAY.d, hh = d.getHours(), mm = d.getMinutes(), h12 = hh % 12 || 12;
  var txt = h12 + ":" + (mm < 10 ? "0" : "") + mm + (hh < 12 ? " am" : " pm");
  if (clkTime.textContent !== txt) clkTime.textContent = txt;
  var sub = DAY.wdName + " \u00b7 " + DAY.label + (WX.text ? " \u00b7 " + WX.text : "");
  if (clkDay.textContent !== sub) clkDay.textContent = sub;
}

/* ---------- lunch, every day ----------
   12:00 to 12:30: Erica, Allyson and Carla go out, Stephanie, Debbie and Olivia eat at their desks on their phones.
   1:00 to 1:30: Luis goes out. The empty desks show a "Lunch time" card. */
function LUNCH_T(){ var L = LUNCH_T0(); if (MARISSA_IN) L.marissa = [12, 12.5, "desk"]; return L; }
function LUNCH_T0(){ return { erica:[12.5, 13, "out"], allyson:[12.5, 13, "out"], carla:[12, 12.5, "out"], luis:[13, 13.5, "out"],
  stephanie:[12, 12.5, "desk"], debbie:[12, 12.5, "desk"], olivia:[12, 12.5, "desk"] }; }
var LUNCH = LUNCH_T();
var lunchCardTex = null;
/* what each of them eats at the desk: Stephanie a sandwich, Olivia a wrap, Debbie a salad with a fork */
function lunchFood(p){
  var f = new T.Group(), kind = "fork"; /* everyone eating at the desk: a bowl next to the keyboard and a fork */
  f.userData.kind = kind;
  var body = new T.Group(); f.add(body); f.userData.body = body;
  if (kind === "sandwich") {
    var bread = M("#d9a865", { roughness:0.9 }), crust = M("#a86a32", { roughness:0.9 });
    add(G.box, bread, 0.1, 0.016, 0.075, 0, -0.016, 0.03, body, false);
    add(G.box, M("#5aa04a", { roughness:0.7 }), 0.106, 0.008, 0.08, 0, -0.004, 0.03, body, false);
    add(G.box, M("#d9534f", { roughness:0.7 }), 0.098, 0.007, 0.072, 0, 0.003, 0.03, body, false);
    add(G.box, M("#f2d16b", { roughness:0.7 }), 0.1, 0.005, 0.074, 0, 0.009, 0.03, body, false);
    add(G.box, bread, 0.1, 0.016, 0.075, 0, 0.02, 0.03, body, false);
    add(G.box, crust, 0.102, 0.004, 0.077, 0, 0.029, 0.03, body, false);
  } else if (kind === "wrap") {
    var wr = add(G.cyl, M("#e8d2a0", { roughness:0.9 }), 0.028, 0.13, 0.028, 0, 0, 0.05, body, false); wr.rotation.x = Math.PI / 2;
    var fill = add(G.cyl, M("#6aa84f", { roughness:0.7 }), 0.024, 0.01, 0.024, 0, 0, 0.116, body, false); fill.rotation.x = Math.PI / 2;
    add(G.box, M("#ffffff", { roughness:0.8 }), 0.06, 0.06, 0.05, 0, 0, 0.0, body, false);
  } else {
    var steel = M("#c9cdd3", { roughness:0.25, metalness:0.8 });
    add(G.box, steel, 0.012, 0.006, 0.17, 0, 0, 0.06, body, false);
    add(G.box, steel, 0.026, 0.004, 0.035, 0, 0.003, 0.155, body, false);
    f.userData.bite = add(G.sphere || G.box, M("#5aa04a", { roughness:0.7 }), 0.022, 0.016, 0.022, 0, 0.013, 0.16, body, false);
  }
  f.traverse(function(o){ o.userData.dyn = true; o.castShadow = false; });
  f.visible = false; scene.add(f);
  return f;
}
var _fh = new V3(), _fm = new V3(), _fl = new V3();
/* ---------- a fresh hot drink: carried back from the kitchen in the hand, then steaming on the desk ---------- */
var STEAM_TEX = (function(){
  var c = document.createElement("canvas"); c.width = c.height = 64; var g = c.getContext("2d");
  var gr = g.createRadialGradient(32, 32, 0, 32, 32, 32); gr.addColorStop(0, "rgba(255,255,255,0.9)"); gr.addColorStop(0.5, "rgba(255,255,255,0.35)"); gr.addColorStop(1, "rgba(255,255,255,0)");
  g.fillStyle = gr; g.fillRect(0, 0, 64, 64); var tx = new T.CanvasTexture(c); return tx;
})();
function steamPuffs(parent, y0){
  var puffs = [];
  for (var i = 0; i < 4; i++) {
    var sp = new T.Sprite(new T.SpriteMaterial({ map:STEAM_TEX, transparent:true, depthWrite:false, opacity:0, color:0xf4f6f8 }));
    sp.position.y = y0; sp.renderOrder = 5; sp.userData.dyn = true; parent.add(sp); puffs.push(sp);
  }
  return { list:puffs, y0:y0 };
}
function steamTick(st, t, strength){
  st.list.forEach(function(sp, i){
    var ph = (t * 0.42 + i / st.list.length) % 1;
    sp.position.set(Math.sin(t * 1.3 + i * 2.1) * 0.012 * ph, st.y0 + ph * 0.16, Math.cos(t * 1.1 + i) * 0.008 * ph);
    var sc = 0.025 + ph * 0.06; sp.scale.set(sc, sc, sc);
    sp.material.opacity = Math.sin(Math.PI * ph) * 0.42 * strength;
  });
}
function cupColor(p){ return p.id === "olivia" ? "#b9d3bd" : p.id === "debbie" ? "#e9d6c0" : p.side > 0 ? "#ffffff" : "#E31837"; }
function carryCupMake(p){
  var g = new T.Group(); g.visible = false; scene.add(g);
  var mat = M(cupColor(p), { roughness:0.4 });
  add(G.cyl, mat, 0.034, 0.085, 0.034, 0, 0, 0, g, false);
  add(G.box, mat, 0.012, 0.04, 0.008, 0.04, 0.005, 0, g, false);
  add(G.cyl, M(drinkOf(p) === "tea" ? "#a86a2c" : "#3b2416", { roughness:0.2 }), 0.03, 0.004, 0.03, 0, 0.038, 0, g, false);
  p.carry = g; p.carrySteam = steamPuffs(g, 0.05);
  var ds = new T.Group(); ds.visible = false; scene.add(ds); p.deskSteam = ds; p.deskSteamP = steamPuffs(ds, 0.06);
}
function cupTick(p, t){
  if (p.guest || p.remote || !p.rig || !p.rig.b || !p.rig.b.RightHand) return;
  if (!p.carry) carryCupMake(p);
  var b = p.rig.b, tr = p.trip, fetching = tr && tr.kind === "coffee";
  /* the desk cup goes with them to the kitchen */
  if (fetching && p.cup && !(MISHAP.cur && MISHAP.cur.cup === p.cup)) { if (p.cup.visible) { p.cup.visible = false; p.cupAway = true; } }
  else if (p.cupAway && !fetching) { p.cupAway = false; if (p.cup) p.cup.visible = true; p.hotUntil = t + 180 + 120 * ((Math.floor(t) * 0.618 + p.idx * 0.37) % 1); }
  /* !! matters: three.js only hides an object when visible is exactly false, a null left the mug drawn at the origin */
  var carrying = !!(fetching && tr.back && p.root.visible && p.state === "walk" && visAt(p, t));
  if (carrying) {
    b.RightHand.getWorldPosition(_fh);
    /* a hand that has not been posed yet sits at the world origin: never leave the mug standing in the middle of the floor */
    if (Math.abs(_fh.x) < 0.01 && Math.abs(_fh.z) < 0.01) carrying = false;
  }
  p.carry.visible = carrying;
  if (carrying) {
    b.RightHandMiddle1 ? b.RightHandMiddle1.getWorldPosition(_fm) : _fm.copy(_fh);
    p.carry.position.copy(_fh).lerp(_fm, 0.55); p.carry.position.y -= 0.03;
    p.carry.rotation.set(0, p.heading + Math.PI / 2, 0);
    steamTick(p.carrySteam, t, 1);
  }
  /* back at the desk: the cup keeps steaming for a few minutes, fading as it cools */
  var hot = !carrying && p.cup && p.cup.visible && p.root.visible && p.hotUntil > t && !(p.mug && p.mug.visible);
  p.deskSteam.visible = !!hot;
  if (hot) {
    p.cup.getWorldPosition(p.deskSteam.position);
    steamTick(p.deskSteamP, t, clamp((p.hotUntil - t) / 120, 0.25, 1));
  }
}
/* a sip of water about every half minute while eating (0 = eating, 1 = glass at the mouth) */
function eatDrink(p, u){ var per = 31 + ((p.idx || 0) % 3) * 4; return bump(u % per, per - 7, per - 3.2, 0.7); }
var _bw = new V3(), _bw2 = new V3(), WATER_GLASS = null;
function handGlass(){
  if (!WATER_GLASS) {
    WATER_GLASS = new T.Group();
    add(G.cyl, new T.MeshStandardMaterial({ color:0xd8eef7, roughness:0.05, transparent:true, opacity:0.45 }), 0.035, 0.1, 0.035, 0, 0, 0, WATER_GLASS, false);
    add(G.cyl, new T.MeshStandardMaterial({ color:0x7cc4e8, roughness:0.1, transparent:true, opacity:0.6 }), 0.031, 0.065, 0.031, 0, -0.012, 0, WATER_GLASS, false);
  }
  var g = WATER_GLASS.clone(); g.traverse(function(o){ o.userData.dyn = true; }); g.visible = false; scene.add(g); return g;
}
function foodInHand(p, b, t, a, w){
  var f = p.food, on = a.n === "eat" && w > 0.3 && lunchNow(p) === "desk" && b.RightHand && b.RightHandMiddle1;
  var drink = on ? eatDrink(p, t) : 0;
  if (on && !p.handGlass) p.handGlass = handGlass();
  if (p.handGlass) {
    p.handGlass.visible = !!on && drink > 0.3 && p.root.visible;
    if (p.handGlass.visible) { b.RightHand.getWorldPosition(_bw); b.RightHandMiddle1.getWorldPosition(_bw2); p.handGlass.position.copy(_bw).lerp(_bw2, 0.6); p.handGlass.position.y += 0.02; p.handGlass.rotation.set(0, 0, 0); }
  }
  if (p.deskGlass) p.deskGlass.visible = lunchNow(p) === "desk" && p.state === "sit" && !(p.handGlass && p.handGlass.visible);
  f.visible = !!on && drink < 0.3;
  if (!f.visible) return;
  /* held in the fingers, pointing out of the hand */
  b.RightHand.getWorldPosition(_fh); b.RightHandMiddle1.getWorldPosition(_fm);
  f.position.copy(_fh).lerp(_fm, 0.8); f.scale.setScalar(1.6);
  _fl.subVectors(_fm, _fh).normalize().add(f.position);
  f.lookAt(_fl);
  /* half an hour of bites: the sandwich and the wrap get shorter, the fork picks up a new bite each time */
  var left = 1 - 0.65 * clamp((DAY.h - 12) / 0.5, 0, 1);
  if (f.userData.kind !== "fork") f.userData.body.scale.set(1, 1, left);
  else f.userData.bite.visible = !biteChew(p, t - a.t0);
}
function lunchProps(p, g){
  var L = LUNCH_T()[p.id];
  if (!L) return;
  if (L[2] === "desk") {
    /* a salad bowl right next to the keyboard, and a glass of water beside it */
    var box = new T.Group(); box.position.set(0.24, 0.765, -0.6); g.add(box);
    add(G.cyl, M("#f4f1ea", { roughness:0.5 }), 0.15, 0.06, 0.15, 0, 0.03, 0, box, false);
    add(G.cyl, M("#e6e1d6", { roughness:0.6 }), 0.1, 0.02, 0.1, 0, 0.005, 0, box, false);
    add(G.cyl, M("#5aa04a", { roughness:0.8 }), 0.13, 0.02, 0.13, 0, 0.058, 0, box, false);
    add(G.box, M("#d9534f", { roughness:0.7 }), 0.03, 0.018, 0.03, 0.03, 0.07, 0.015, box, false);
    add(G.box, M("#f2d16b", { roughness:0.7 }), 0.028, 0.016, 0.028, -0.032, 0.07, -0.02, box, false);
    add(G.box, M("#d9a441", { roughness:0.7 }), 0.026, 0.016, 0.026, -0.008, 0.072, 0.035, box, false);
    var gl = new T.Group(); gl.position.set(-0.3, 0.815, -0.6); g.add(gl);
    add(G.cyl, new T.MeshStandardMaterial({ color:0xd8eef7, roughness:0.05, transparent:true, opacity:0.45 }), 0.035, 0.1, 0.035, 0, 0, 0, gl, false);
    add(G.cyl, new T.MeshStandardMaterial({ color:0x7cc4e8, roughness:0.1, transparent:true, opacity:0.6 }), 0.031, 0.065, 0.031, 0, -0.012, 0, gl, false);
    gl.traverse(function(o){ o.userData.dyn = true; }); gl.visible = false; p.deskGlass = gl;
    box.traverse(function(o){ o.userData.dyn = true; });
    box.visible = false; p.lunchBox = box;
    p.food = lunchFood(p);
  } else {
    if (!lunchCardTex) lunchCardTex = canvasTex(256, 128, function(c, w, h){
      c.fillStyle = "#ffffff"; rrect(c, 0, 0, w, h, 14); c.fill();
      c.fillStyle = "#E31837"; c.fillRect(0, 0, w, 22);
      c.fillStyle = "#2b3038"; c.font = "800 44px " + FONT; c.textAlign = "center"; c.textBaseline = "middle"; c.fillText("Lunch time", w / 2, 66);
      c.fillStyle = "#6b7280"; c.font = "600 22px " + FONT; c.fillText("Back in 30 min", w / 2, 104);
    });
    var cg = new T.Group(); cg.position.set(0, 0.765, -0.32); g.add(cg);
    var cm = new T.MeshBasicMaterial({ map:lunchCardTex, side:T.DoubleSide, toneMapped:false });
    p.cardMat = cm;
    var f1 = new T.Mesh(G.plane, cm); f1.scale.set(0.3, 0.15, 1); f1.position.set(0, 0.07, 0.03); f1.rotation.x = -0.35; cg.add(f1);
    var f2 = new T.Mesh(G.plane, cm); f2.scale.set(0.3, 0.15, 1); f2.position.set(0, 0.07, -0.03); f2.rotation.set(0.35, Math.PI, 0); cg.add(f2);
    cg.traverse(function(o){ o.userData.dyn = true; });
    cg.visible = false; p.lunchCard = cg;
  }
}
var meetCardTex = null;
function cardFor(p, kind){
  if (!p.cardMat) return;
  if (kind === "meeting") {
    if (!meetCardTex) meetCardTex = canvasTex(256, 128, function(c, w, h){
      c.fillStyle = "#ffffff"; rrect(c, 0, 0, w, h, 14); c.fill();
      c.fillStyle = "#3b6fd8"; c.fillRect(0, 0, w, 22);
      c.fillStyle = "#2b3038"; c.font = "800 40px " + FONT; c.textAlign = "center"; c.textBaseline = "middle"; c.fillText("In a meeting", w / 2, 66);
      c.fillStyle = "#6b7280"; c.font = "600 22px " + FONT; c.fillText("Back in 30 min", w / 2, 104);
    });
    if (p.cardMat.map !== meetCardTex) p.cardMat.map = meetCardTex;
  } else if (p.cardMat.map !== lunchCardTex) p.cardMat.map = lunchCardTex;
}
var NO_LUNCH = /[?&]lunch=off/.test(location.search || "");
/* morning arrival: everyone starts at 8, each person shows up somewhere between 8:00 and 8:30, closer to 8 more often.
   The time changes every day but stays the same within a day (seeded by the date and the person). */
function arriveH(p){
  var key = dayKey();
  if (p.arriveKey !== key) {
    var hs = 0; for (var i = 0; i < p.id.length; i++) hs = (hs * 31 + p.id.charCodeAt(i)) % 100000;
    var r = seeded((key * 7919 + hs * 104729) % 2147483646 + 1); r(); r();
    var S = SCHEDULE[p.id];
    p.arriveKey = key; p.arriveAt = S ? lerp(S.arrive[0], S.arrive[1], Math.pow(r(), 1.5)) : 8 + 0.5 * Math.pow(r(), 1.8);
  }
  var wu = wfhUntil(p);
  return wu ? Math.max(p.arriveAt, wu) : p.arriveAt;
}
/* each person's week: when they usually come in and leave. Nobody works from home unless Luis asks for it (then a WFH_DAYS entry, 20 Nov) */
var SCHEDULE = {
  luis:{ arrive:[7.5, 7.8], leave:[16, 16.05] },
  stephanie:{ arrive:[7.85, 8.15], leave:[16.5, 16.8] },
  debbie:{ arrive:[7.75, 8.05], leave:[16.25, 16.6] },
  olivia:{ arrive:[8.15, 8.45], leave:[16.75, 16.97] },
  carla:{ arrive:[8.05, 8.45], leave:[16.6, 16.95] },
  erica:{ arrive:[8.2, 8.55], leave:[16.7, 16.97] },
  allyson:{ arrive:[8.0, 8.35], leave:[16.6, 16.9] },
  marissa:{ arrive:[7.9, 8.3], leave:[16.5, 16.85] }
};
var NO_WFH = /[?&]wfh=off/.test(location.search || "");
/* Ontario holidays the office closes for */
var HOLIDAYS = { "2026-01-01":"New Year's Day", "2026-02-16":"Family Day", "2026-04-03":"Good Friday", "2026-05-18":"Victoria Day", "2026-07-01":"Canada Day", "2026-08-03":"Civic Holiday",
  "2026-09-07":"Labour Day", "2026-10-12":"Thanksgiving", "2026-12-24":"Christmas Eve", "2026-12-25":"Christmas Day", "2026-12-28":"Boxing Day", "2026-12-31":"New Year's Eve",
  "2027-01-01":"New Year's Day", "2027-02-15":"Family Day", "2027-03-26":"Good Friday", "2027-05-24":"Victoria Day", "2027-07-01":"Canada Day", "2027-08-02":"Civic Holiday",
  "2027-09-06":"Labour Day", "2027-10-11":"Thanksgiving", "2027-12-24":"Christmas Eve", "2027-12-27":"Christmas Day", "2027-12-28":"Boxing Day", "2027-12-31":"New Year's Eve" };
var Q_HOLIDAY = /[?&]holiday=1/.test(location.search || "");
function holidayNow(){
  if (Q_HOLIDAY) return "Holiday";
  var d = DAY.d || worldDate(), k = d.getFullYear() + "-" + ("0" + (d.getMonth() + 1)).slice(-2) + "-" + ("0" + d.getDate()).slice(-2);
  return DAYQ.day >= 0 ? "" : (HOLIDAYS[k] || "");
}
function dayRand(p, salt){
  var d = DAY.d || worldDate(), key = d.getFullYear() * 1000 + d.getMonth() * 40 + d.getDate();
  var hs = salt; for (var i = 0; i < p.id.length; i++) hs = (hs * 31 + p.id.charCodeAt(i)) % 100000;
  var r = seeded((key * 7919 + hs * 104729) % 2147483646 + 1); r(); r(); return r();
}
/* days at home, only when Luis asks (YYYY-MM-DD: ids) */
/* "id@13" = at home in the morning, walks in at 1 pm */
var WFH_DAYS = { "2026-12-10":["erica@13"] };
function wfhUntil(p){ var e = WFH_DAYS[dateKeyStr()], m = null; (e || []).forEach(function(x){ var a = x.split("@"); if (a[0] === p.id && a[1]) m = +a[1]; }); return m || 0; }
/* out of office days, only when Luis asks (YYYY-MM-DD: ids). Away all day, shown as Out of office */
var OOO_DAYS = {};
/* vacations, only when Luis asks (id: [first day, last day], YYYY-MM-DD; "" last day = until Luis says she is back). A remote colleague on vacation has the TV off all day */
var VACATIONS = { stephanieb:["2026-12-14", ""] };
function onVacation(p){ var v = VACATIONS[p.id], k = dateKeyStr(); return !!v && k >= v[0] && (!v[1] || k <= v[1]); }
function remoteOffNow(p){ return !!DAY.closed || DAY.h >= 17 || DAY.h < arriveH(p) || onVacation(p); }
function oooToday(p){ var o = OOO_DAYS[dateKeyStr()]; return !!o && o.indexOf(p.id) >= 0; }
function dateKeyStr(){ var d = DAY.d || worldDate(); return d.getFullYear() + "-" + ("0" + (d.getMonth() + 1)).slice(-2) + "-" + ("0" + d.getDate()).slice(-2); }
function wfhToday(p){
  if (NO_WFH) return false;
  if (oooToday(p)) return true;
  var extra = WFH_DAYS[dateKeyStr()];
  if (extra && extra.indexOf(p.id) >= 0) return true;
  var wu = wfhUntil(p); if (wu) return DAY.h < wu;
  var S = SCHEDULE[p.id]; return !!S && !!S.wfh && S.wfh.indexOf(DAY.wd) >= 0;
}
/* now and then someone stays late to finish one last thing */
function lateToday(p){ return !p.remote && !p.guest && p.id !== "luis" && dayRand(p, 77) < 0.12; }
function leaveOf(p){
  var key = dayKey();
  if (p.leaveKey !== key) { p.leaveKey = key; p.leaveAt = leaveOf0(p); }
  return p.leaveAt;
}
function leaveOf0(p){
  var S = SCHEDULE[p.id];
  var h = S ? lerp(S.leave[0], S.leave[1], dayRand(p, 13)) : (p.leaveH || 17);
  /* staying late never goes past 5:30 pm */
  return lateToday(p) ? 17.17 + 0.33 * dayRand(p, 5) : h;
}
/* Friday team call: every Friday 11:00 to 11:30 everyone in the office joins the same video call from their desk */
var TEAMCALL_FORCE = /[?&]teamcall=1/.test(location.search || "");
function teamCallNow(){ return TEAMCALL_FORCE || (!!DAY.fri && !DAY.closed && DAY.h >= 11 && DAY.h < 11.5); }
function homeNow(p){ return !p.guest && !p.remote && (!!DAY.closed || wfhToday(p) || DAY.h >= leaveOf(p) || DAY.h < arriveH(p)); }
var OFFICE_DARK = 0;
/* how dark the office should be right now (the lights fade toward it): at 5 pm the office lights go off and it is
   properly dark (only the Christmas lights stay on), a bit darker as the night goes on; at 8 am they come back on.
   World logic reads this, never the fading OFFICE_DARK, so it does not depend on when the page was opened. */
function darkTarget(){
  var hh = DAY.h, dark = 0;
  if (DAY.closed) dark = 1;
  else {
    if (hh >= 17) dark = 0.88 + 0.12 * clamp((hh - 17) / 3, 0, 1);
    else if (hh < 8) dark = 1;
    /* someone still working: half the lights stay on over the desks */
    if (dark > 0.5 && PEOPLE.some(function(q){ return !q.guest && !q.remote && q.state === "sit" && visAt(q, WT()); })) dark = 0.5;
  }
  return dark;
}
function officeHours(t, dt){
  var dark = darkTarget();
  OFFICE_DARK = lerp(OFFICE_DARK, dark, 1 - Math.exp(-dt * 2.2));
  /* a power cut darkens the office at once, on top of whatever the hour does */
  var BK = blkLvl(WT()), OD = Math.max(OFFICE_DARK, 0.92 * BK);
  elecApply(BK);
  weatherTick(t);
  if (TROPHY) TROPHY.spin.rotation.y = (t * 0.6) % (Math.PI * 2);
  /* the sky outside the office goes dark too */
  if (!officeHours.bg) officeHours.bg = { day:scene.background.clone(), night:new T.Color(0x0b0f17) };
  scene.background.copy(officeHours.bg.day).lerp(officeHours.bg.night, OFFICE_DARK);
  var k = 1 - 0.96 * OD;
  if (!officeHours.base) officeHours.base = { sun:sun.intensity, fill:fill.intensity, hemi:hemiL.intensity, logo:logoLight.intensity, exp:renderer.toneMappingExposure, env:scene.environmentIntensity !== undefined ? scene.environmentIntensity : 1 };
  renderer.toneMappingExposure = officeHours.base.exp * (1 - 0.45 * OD);
  var nightEl = officeHours.el || (officeHours.el = document.getElementById("night"));
  var op = (OD > 0.02 ? OD * 0.3 : 0).toFixed(2); if (nightEl.style.opacity !== op) nightEl.style.opacity = op;
  sun.intensity = officeHours.base.sun * k; fill.intensity = officeHours.base.fill * k; hemiL.intensity = officeHours.base.hemi * (1 - 0.94 * OD);
  logoLight.intensity = officeHours.base.logo * (1 - 0.75 * OD);
  /* the room environment light is most of the daylight look: turn it down on every material too */
  if (Math.abs(OD - (officeHours.envAt === undefined ? -1 : officeHours.envAt)) > 0.01) {
    officeHours.envAt = OD;
    if (!officeHours.mats) {
      officeHours.mats = [];
      scene.traverse(function(o){ var ms = o.material ? (Array.isArray(o.material) ? o.material : [o.material]) : []; ms.forEach(function(m){ if (m.envMapIntensity !== undefined && !m.userData.envBase && officeHours.mats.indexOf(m) < 0) { m.userData.envBase = m.envMapIntensity; officeHours.mats.push(m); } }); });
    }
    var ek = 1 - 0.95 * OD;
    for (var mi = 0; mi < officeHours.mats.length; mi++) officeHours.mats[mi].envMapIntensity = officeHours.mats[mi].userData.envBase * ek;
  }
  PEOPLE.forEach(function(q){
    var sc = q.deskGroup && q.deskGroup.userData.screens; if (!sc) return;
    var gone = q.state === "away" && q.trip && q.trip.kind === "home", off = gone || BK > 0.5 ? 0 : 1;
    if (q.chairG && q.chairBase && !(q.roll > 0.002)) {
      q.tuck = lerp(q.tuck || 0, gone ? 1 : 0, 1 - Math.exp(-dt * 1.5));
      q.chairG.position.set(q.chairBase.x, q.chairBase.y, q.chairBase.z - 0.36 * q.tuck);
      if (gone) q.chairG.rotation.y = lerp(q.chairG.rotation.y, 0, 1 - Math.exp(-dt * 2));
    }
    /* screens switch off at once: plain black, no fade */
    sc.forEach(function(m){ if (m.material.color.r !== off) m.material.color.setScalar(off); });
  });
}
function lunchNow(p){ if (NO_LUNCH) return ""; var L = LUNCH[p.id]; return L && DAY.h >= L[0] && DAY.h < L[1] && DAY.wd > 0 && DAY.wd < 6 ? L[2] : ""; }

/* ---------- seasonal themes ----------
   Halloween runs from Oct 15 to Nov 1 and Christmas from Nov 12 (after Remembrance Day) to Jan 6, picked from today's date, then the office
   goes back to normal on its own. ?theme=halloween, ?theme=christmas or ?theme=none overrides the date. */
var SEASON = (function(){
  var q = /[?&]theme=(halloween|christmas|none)\b/.exec(location.search || "");
  if (q) return q[1];
  var now = torontoAt(WORLD_NOW()), m = now.mo, d = now.d;
  if ((m === 10 && d >= 15) || (m === 11 && d <= 1)) return "halloween";
  if ((m === 11 && d >= 12) || m === 12 || (m === 1 && d <= 6)) return "christmas";
  return "none";
})();
var SEASONS = {
  halloween:{
    banner:"HAPPY HALLOWEEN", pennants:["#e8731c", "#2a2230", "#7a4bb0"], bulbs:["#ff8a1f", "#9b5cff"],
    says:["Trick or treat?", "Trick or treat?", "Trick or treat?", "Who carved the pumpkins?"],
    replies:["Candy is on the empty desk!", "Treat, obviously.", "Only if it's chocolate.", "Nice costume!"],
    costume:{ carla:"witch", marissa:"witch", olivia:"cat", stephanieb:"cat", stephanie:"badbunny" }
  },
  christmas:{
    banner:"MERRY & BRIGHT", pennants:["#c8202f", "#1f7a45", "#c8202f", "#d9a531"], bulbs:["#ffd98a", "#ffe9b8", "#ffd98a", "#ff3b3b"],
    /* Luis, 8 Dec: the old holiday lines repeated too much, now each line has its own answer, and many more */
    pairs:[["Love the lights on the tree today.", "So cozy."], ["Only a few weeks to the break!", "Can't wait."], ["Did you see the snowman by the entrance?", "So cute lol"], ["I could watch the tree lights all day.", "Same."], ["Gift wrapping tonight?", "Every night this week lol"], ["Who brought the candy canes?", "Whoever it was, thank you!"], ["Holiday music in here today?", "Always lol"], ["Hot chocolate weather.", "With marshmallows."], ["The garlands look amazing.", "So festive."], ["What are you giving your family this year?", "Still deciding lol"], ["I finished another gift!", "Look at you lol"], ["Cookies at the party, right?", "Lots of cookies."], ["Is it snowing yet?", "Not yet lol"], ["I love the office in December.", "Best time of year."], ["Christmas movie tonight?", "Already picked lol"], ["How many gifts left?", "Too many lol"], ["The poinsettias look great.", "So red and pretty."], ["I'm in such a holiday mood.", "Me too!"], ["Did you see the reindeer?", "They're adorable."], ["My house smells like gingerbread.", "Lucky you."], ["Holiday market this weekend?", "Yes! Want to come?"], ["Look at all the stockings.", "So cute."], ["The tree gets better every day.", "New ornament today?"], ["I need more wrapping paper.", "Ran out already? lol"], ["Are you ready for the holidays?", "Almost lol"], ["Christmas lunch soon!", "Can't wait."], ["Festive sweater for the party?", "Already picked lol"], ["Did you put lights on your house?", "Just a few."], ["This tree is so pretty at night.", "We should leave it on lol"], ["Festive desk today!", "Thank you lol"], ["Holiday cards are done!", "So organized."], ["I'm humming Christmas songs all day.", "Same lol"], ["Cozy day in the office.", "The best kind."], ["Hot cider sounds good right now.", "So good."], ["Who's decorating the tree today?", "Someone at eleven lol"], ["Snow is coming this weekend, I heard.", "Finally!"], ["I love these little lights.", "So warm."], ["Elf or Home Alone?", "Both lol"], ["Did you bake anything this week?", "Shortbread!"], ["Almost the weekend.", "Almost!"], ["The office looks like a holiday card.", "It really does."], ["Peppermint or gingerbread?", "Peppermint lol"], ["Wrapping gifts is my cardio lol", "Same lol"], ["I see a new ornament on the tree.", "Every day one more."]],
    says:[], replies:[],
    costume:{ carla:"santa", marissa:"santa", debbie:"santa", erica:"santa", stephanieb:"santa", olivia:"santa", allyson:"santa", stephanie:"santa", luis:"santa", nolan:"santa", elena:"santa", tessa:"santa", grant:"santa", hana:"santa" }
  }
};
var SZ = SEASONS[SEASON] || null;
var seasonFx = { bats:[], mist:[], snow:[], bulbMats:[], glow:[], lamps:[], faceMat:null, next:0, line:null };
var green2 = null;

/* costume touches, built in the head's bind-pose space like the rest of the hair */
function costume(p, g){
  var kind = SZ && SZ.costume[p.id];
  if (!kind) return;
  if (kind === "witch" || kind === "santa") {
    var hg = new T.Group(); hg.position.set(0, 1.808, -0.01); hg.rotation.set(-0.12, 0, kind === "witch" ? 0.08 : -0.1); g.add(hg);
    if (kind === "witch") {
      var hat = M("#231d2b", { roughness:0.8 }), band = M("#e8731c", { roughness:0.6 });
      add(G.cyl, hat, 0.16, 0.008, 0.16, 0, 0, 0, hg, false);
      var cone = new T.Mesh(new T.ConeGeometry(0.096, 0.22, 20), hat); cone.position.set(0, 0.11, 0); cone.rotation.z = 0.12; hg.add(cone);
      add(G.cyl, band, 0.094, 0.022, 0.094, 0, 0.018, 0, hg, false);
    } else {
      var red = M("#c8202f", { roughness:0.85 }), fur = M("#f4f1ea", { roughness:1 });
      add(G.cyl, fur, 0.122, 0.046, 0.122, 0, 0, 0, hg, false);
      var sc = new T.Mesh(new T.ConeGeometry(0.11, 0.2, 20), red); sc.position.set(0.015, 0.104, -0.01); sc.rotation.z = -0.15; hg.add(sc);
      add(G.sph, fur, 0.026, 0.026, 0.026, 0.033, 0.205, -0.01, hg, false);
    }
  } else if (kind === "cat") {
    var ear = M("#1d1b20", { roughness:0.7 }), pink = M("#e9a2b4", { roughness:0.8 });
    [-1, 1].forEach(function(s){
      var eg = new T.Group(); eg.position.set(s * 0.062, 1.8, 0.0); eg.rotation.set(-0.1, 0, -s * 0.38); g.add(eg);
      var c1 = new T.Mesh(new T.ConeGeometry(0.03, 0.06, 4), ear); c1.rotation.y = Math.PI / 4; c1.scale.z = 0.45; eg.add(c1);
      var c2 = new T.Mesh(new T.ConeGeometry(0.018, 0.036, 4), pink); c2.position.set(0, -0.006, 0.008); c2.rotation.y = Math.PI / 4; c2.scale.z = 0.3; eg.add(c2);
    });
  }
  /* badbunny has nothing on the head: the whole look is on the torso, see costumeBody */
}
/* Bad Bunny's Super Bowl LX look: all cream, a collared shirt and tie under an "OCASIO 64" jersey.
   The clothes turn cream through OUTFIT; the collar, the tie and the lettering sit on the chest and follow Spine2 */
var COSTUME_OUTFIT = { badbunny:{ shirt:"#ece3cf", pants:"#e3d8c1", shoe:"#f3f0e8", trim:"#d6c7a8" } };
function jerseyTex(){
  return canvasTex(256, 256, function(g, w, h){
    g.fillStyle = "#6a4f33"; g.textAlign = "center"; g.textBaseline = "alphabetic";
    g.font = "800 40px " + FONT; g.fillText("OCASIO", w / 2, 58);
    g.font = "900 150px " + FONT; g.lineWidth = 6; g.strokeStyle = "#b89a6a"; g.strokeText("64", w / 2, 210); g.fillText("64", w / 2, 210);
  });
}
function costumeBody(p, model, body){
  var kind = SZ && SZ.costume[p.id];
  if (kind !== "badbunny") return;
  /* front and back of the chest along the centre line, measured on the bind-pose body like the trench belt */
  var pos = body.geometry.attributes.position, n = body.userData.surfN || pos.count;
  function depth(Y, front){
    var z = front ? -1 : 1;
    for (var i = 0; i < n; i++) {
      if (Math.abs(pos.getY(i) - Y) > 0.012 || Math.abs(pos.getX(i)) > 0.05) continue;
      z = front ? Math.max(z, pos.getZ(i)) : Math.min(z, pos.getZ(i));
    }
    return z;
  }
  var zNeck = depth(1.44, true), zTie = depth(1.37, true), zChest = depth(1.27, true), zBack = depth(1.24, false);
  if (zNeck < 0 || zChest < 0 || zBack > 0) return;
  var g = new T.Group(); model.add(g);
  var collar = M("#ffffff", { roughness:0.75 }), tie = M("#a8865a", { roughness:0.55 });
  /* shirt collar points either side of the knot */
  [-1, 1].forEach(function(s){
    var cp = add(G.box, collar, 0.05, 0.03, 0.008, s * 0.026, 1.442, zNeck + 0.03, g, false);
    cp.rotation.set(-0.2, 0, s * 0.55);
  });
  /* tie: a knot at the collar and a short blade that tucks under the jersey */
  add(G.box, tie, 0.022, 0.02, 0.012, 0, 1.43, zNeck + 0.032, g, false);
  var blade = add(G.box, tie, 0.026, 0.07, 0.006, 0, 1.39, (zNeck + zTie) / 2 + 0.03, g, false);
  blade.rotation.x = Math.atan2(zNeck - zTie, 0.07);
  /* jersey lettering on both sides */
  var lm = new T.MeshStandardMaterial({ map:jerseyTex(), transparent:true, roughness:0.7, depthWrite:false, polygonOffset:true, polygonOffsetFactor:-2, polygonOffsetUnits:-2 });
  var front = new T.Mesh(G.plane, lm); front.scale.set(0.15, 0.15, 1); front.position.set(0, 1.27, zChest + 0.028); g.add(front);
  var back = new T.Mesh(G.plane, lm); back.scale.set(0.17, 0.17, 1); back.position.set(0, 1.24, zBack - 0.028); back.rotation.y = Math.PI; g.add(back);
  model.updateMatrixWorld(true);
  model.getObjectByName("mixamorigSpine2").attach(g);
}

function pumpkin(parent, x, y, z, s, lit, ry){
  var g = new T.Group(); g.position.set(x, y, z); g.scale.setScalar(s); g.rotation.y = ry || 0; parent.add(g);
  var skin = M("#e8731c", { roughness:0.55 }), stem = M("#5a4a2a", { roughness:0.9 });
  for (var i = 0; i < 8; i++) { var a = i * Math.PI / 4; add(G.sph, skin, 0.44, 0.7, 0.44, Math.cos(a) * 0.54, 0.7, Math.sin(a) * 0.54, g, false).rotation.y = -a; }
  add(G.sph, skin, 0.82, 0.68, 0.82, 0, 0.7, 0, g, false);
  add(G.cyl, stem, 0.08, 0.32, 0.08, 0.02, 1.45, 0, g, false).rotation.z = 0.25;
  if (lit) {
    var face = new T.Mesh(G.plane, seasonFx.faceMat);
    face.scale.set(1.15, 0.85, 1); face.position.set(0, 0.72, 0.985); g.add(face);
  }
  return g;
}
/* every light bulb is remembered so it can glow at night */
function glowBulb(m, color){
  m.updateWorldMatrix(true, false);
  seasonFx.glow.push({ p:m.getWorldPosition(new V3()), c:new T.Color(color) });
  return m;
}
function stringLights(pts, sag, step, wireColor){
  var bulbs = SZ.bulbs.map(function(c){ var m = new T.MeshBasicMaterial({ color:c, toneMapped:false }); m.userData.base = new T.Color(c); seasonFx.bulbMats.push(m); return m; });
  var path = [], n = 0;
  for (var s = 0; s < pts.length - 1; s++) {
    var a = pts[s], b = pts[s + 1], len = a.distanceTo(b), k = Math.max(2, Math.round(len / step));
    for (var j = 0; j <= k; j++) {
      if (j === 0 && s > 0) continue;
      var u = j / k, p = new V3().lerpVectors(a, b, u); p.y -= sag * 4 * u * (1 - u);
      path.push(p);
      if (j > 0 && j < k) { glowBulb(add(G.lowSph, bulbs[n % bulbs.length], 0.022, 0.032, 0.022, p.x, p.y - 0.035, p.z, scene, false), SZ.bulbs[n % bulbs.length]); n++; }
    }
  }
  var wire = new T.Mesh(new T.TubeGeometry(new T.CatmullRomCurve3(path), path.length * 3, 0.006, 4, false), M(wireColor, { roughness:0.8 }));
  scene.add(wire);
}
function bannerTex(text, cols){
  return canvasTex(1024, 160, function(g, w, h){
    var letters = text.split(""), n = letters.length, pw = (w - 40) / n;
    g.strokeStyle = "#3a3330"; g.lineWidth = 4; g.beginPath(); g.moveTo(10, 18); g.quadraticCurveTo(w / 2, 52, w - 10, 18); g.stroke();
    letters.forEach(function(ch, i){
      if (ch === " ") return;
      var x0 = 20 + i * pw, cx = x0 + pw / 2, u = (cx - 10) / (w - 20), top = 18 + 68 * u * (1 - u);
      g.fillStyle = cols[i % cols.length];
      g.beginPath(); g.moveTo(x0 + 3, top); g.lineTo(x0 + pw - 3, top); g.lineTo(cx, top + 118); g.closePath(); g.fill();
      g.fillStyle = cols[i % cols.length] === "#f2efe8" ? "#c8202f" : "#ffffff";
      g.font = "800 40px " + FONT; g.textAlign = "center"; g.textBaseline = "middle"; g.fillText(ch, cx, top + 40);
    });
  });
}
function webTex(){
  return canvasTex(256, 256, function(g, w, h){
    var cx = w / 2, cy = 0, i, j;
    g.strokeStyle = "rgba(245,245,250,0.85)"; g.lineWidth = 1.6;
    var angs = [];
    for (i = 0; i <= 8; i++) angs.push(Math.PI * (0.06 + 0.88 * i / 8));
    angs.forEach(function(a){ g.beginPath(); g.moveTo(cx, cy); g.lineTo(cx + Math.cos(a) * w * 0.7, cy + Math.sin(a) * h * 0.95); g.stroke(); });
    for (j = 1; j <= 6; j++) {
      var r = j * 0.15;
      g.beginPath();
      angs.forEach(function(a, k){
        var x = cx + Math.cos(a) * w * 0.7 * r, y = cy + Math.sin(a) * h * 0.95 * r;
        if (!k) g.moveTo(x, y); else { var ma = (a + angs[k - 1]) / 2; g.quadraticCurveTo(cx + Math.cos(ma) * w * 0.62 * r, cy + Math.sin(ma) * h * 0.85 * r, x, y); }
      });
      g.stroke();
    }
  });
}
function cornerWeb(x, y, z, ry, size){
  var m = new T.Mesh(G.plane, new T.MeshBasicMaterial({ map:webTex(), transparent:true, depthWrite:false, side:T.DoubleSide, toneMapped:false }));
  m.scale.set(size, size, 1); m.position.set(x, y, z); m.rotation.y = ry; m.renderOrder = 2; scene.add(m);
}
function batGeo(){
  var g = new T.BufferGeometry();
  g.setAttribute("position", new T.Float32BufferAttribute([0,0,0.05, 0.55,0,0.1, 0.44,0,-0.05,  0,0,0.05, 0.44,0,-0.05, 0.27,0,-0.1,  0,0,0.05, 0.27,0,-0.1, 0.1,0,-0.08,  0,0,0.05, 0.1,0,-0.08, 0,0,-0.06], 3));
  g.computeVertexNormals();
  return g;
}
function buildSeason(){
  if (!SZ) return;
  green2 = M("#1f6a3c", { roughness:0.8 });
  /* banner above the logo */
  var ban = new T.Mesh(G.plane, new T.MeshBasicMaterial({ map:bannerTex(SZ.banner, SZ.pennants), transparent:true, depthWrite:false, toneMapped:false }));
  ban.scale.set(3.0, 0.47, 1); ban.position.set(0, 2.82, -3.93); ban.renderOrder = 2; scene.add(ban);
  /* string lights along the top of the left wall and across the logo wall */
  stringLights([new V3(-2.76, 3.02, 5.9), new V3(-2.76, 3.02, 4.6), new V3(-2.76, 3.02, 3.3), new V3(-2.76, 3.02, 2.0), new V3(-2.76, 3.02, 0.7), new V3(-2.76, 3.02, -0.6), new V3(-2.76, 3.02, -1.9), new V3(-2.76, 3.02, -3.2), new V3(-2.7, 3.02, -4.04), new V3(-1.35, 3.02, -4.04), new V3(0, 3.02, -4.04), new V3(1.35, 3.02, -4.04), new V3(2.7, 3.02, -4.04)], 0.14, 0.24, SEASON === "christmas" ? "#1f4a2c" : "#262228");
  /* candy bowl on the empty desk by the entrance */
  var dg0 = emptyDesk.deskGroup, XM = SEASON === "christmas", bowlG = XM ? BY.erica.deskGroup : dg0, bx = XM ? -0.62 : 0.64, bz = XM ? -0.95 : -0.52;
  var bowl = add(G.hcap, M(XM ? "#c8202f" : "#e8731c", { roughness:0.4, side:T.DoubleSide }), 0.12, 0.075, 0.12, bx, 0.84, bz, bowlG, false); bowl.rotation.x = Math.PI;
  var r = seeded(9), candy = ["#f2c14e", "#7a4bb0", "#e84a5f", "#3fb37f", "#ffffff", "#ff8a1f"];
  for (var i = 0; i < 12; i++) { var a = r() * Math.PI * 2, d = r() * 0.075; add(G.lowSph, M(candy[i % candy.length], { roughness:0.35 }), 0.02, 0.014, 0.026, bx + Math.cos(a) * d, 0.835 + r() * 0.02, bz + Math.sin(a) * d, bowlG, false).rotation.y = r() * 3; }
  if (SEASON === "halloween") {
    seasonFx.faceMat = new T.MeshBasicMaterial({ map:canvasTex(128, 96, function(g, w, h){
      g.fillStyle = "#ffcf5a";
      g.beginPath(); g.moveTo(22, 40); g.lineTo(46, 40); g.lineTo(34, 16); g.closePath(); g.fill();
      g.beginPath(); g.moveTo(82, 40); g.lineTo(106, 40); g.lineTo(94, 16); g.closePath(); g.fill();
      g.beginPath(); g.moveTo(20, 56); g.lineTo(36, 66); g.lineTo(48, 58); g.lineTo(64, 70); g.lineTo(80, 58); g.lineTo(92, 66); g.lineTo(108, 56); g.lineTo(98, 82); g.lineTo(30, 82); g.closePath(); g.fill();
    }), transparent:true, toneMapped:false, depthWrite:false });
    seasonFx.faceMat.color.setRGB(1, 0.75, 0.4);
    /* pumpkins: by the door, by the logo wall, on two desks; the lit ones flicker */
    pumpkin(scene, -1.25, 0, 5.85, 0.13, true, 0.6);
    pumpkin(scene, -1.05, 0, 5.62, 0.085, false, 0.2);
    pumpkin(scene, 1.25, 0, 5.85, 0.11, true, 0.9);
    pumpkin(scene, -1.15, 0, -3.78, 0.12, true, 0.7);
    pumpkin(scene, 1.2, 0, -3.8, 0.09, false, 0.4);
    pumpkin(dg0, 0.42, 0.762, -0.78, 0.075, true, 2.36);
    pumpkin(BY.luis.deskGroup, -0.76, 0.762, -0.96, 0.06, false, 0);
    pumpkin(BY.debbie.deskGroup, -0.76, 0.762, -0.96, 0.06, true, -0.6);
    /* cobwebs in the top corners */
    cornerWeb(-2.8 + 0.32, 2.88, -4.09 + 0.32, Math.PI / 4, 0.9);
    cornerWeb(2.8 - 0.2, 0.52, -4.09 + 0.2, -Math.PI / 4, 0.5);
    /* bats circling high over the hallway */
    var bg = batGeo(), batM = new T.MeshBasicMaterial({ color:0x221d27, side:T.DoubleSide });
    for (i = 0; i < 4; i++) {
      var bat = new T.Group(); bat.scale.setScalar(0.36); scene.add(bat);
      add(G.sph, batM, 0.07, 0.06, 0.12, 0, 0, 0, bat, false);
      var wl = new T.Mesh(bg, batM), wr = new T.Mesh(bg, batM); wr.scale.x = -1; bat.add(wl, wr);
      bat.traverse(function(o){ o.userData.dyn = true; });
      seasonFx.bats.push({ g:bat, wl:wl, wr:wr, ph:i * 1.7, cz:[-1.6, 2.4, 0.4, 4.2][i], rx:0.9 + 0.3 * (i % 2), rz:1.2 + 0.25 * i, sp:0.55 + 0.12 * i, y:2.35 + 0.18 * (i % 3) });
    }
    /* thin mist drifting over the floor */
    var mistTex = canvasTex(128, 128, function(g, w, h){
      var gr = g.createRadialGradient(w / 2, h / 2, 2, w / 2, h / 2, w / 2);
      gr.addColorStop(0, "rgba(190,182,214,0.55)"); gr.addColorStop(0.55, "rgba(200,193,222,0.26)"); gr.addColorStop(1, "rgba(210,204,228,0)");
      g.fillStyle = gr; g.fillRect(0, 0, w, h);
    });
    var mistMat = new T.MeshBasicMaterial({ map:mistTex, transparent:true, depthWrite:false, toneMapped:false, opacity:0.7 });
    [[0, 6.2, 3.4], [-0.6, 3.6, 2.6], [0.5, 1.0, 2.8], [-0.3, -1.6, 2.4], [0.4, -3.4, 2.6]].forEach(function(q, k){
      var m = new T.Mesh(G.plane, mistMat); m.rotation.x = -Math.PI / 2; m.scale.set(q[2], q[2] * 0.8, 1);
      m.position.set(q[0], 0.06 + k * 0.004, q[1]); m.renderOrder = 3; m.userData.dyn = true; scene.add(m);
      seasonFx.mist.push({ m:m, x:q[0], z:q[1], ph:k * 1.3 });
    });
  } else if (SEASON === "christmas") {
    /* snow falling past both windows */
    var snowTex = canvasTex(128, 256, function(g, w, h){
      var r = seeded(31);
      for (var i = 0; i < 70; i++) { var sz = 1 + r() * 2.6; g.fillStyle = "rgba(255,255,255," + (0.55 + r() * 0.45).toFixed(2) + ")"; g.beginPath(); g.arc(r() * w, r() * h, sz, 0, Math.PI * 2); g.fill(); }
    });
    snowTex.wrapS = snowTex.wrapT = T.RepeatWrapping;
    [[4.5, 1.5], [-1.05, 1.5]].forEach(function(q, k){
      var tex = snowTex.clone(); tex.needsUpdate = true; tex.repeat.set(q[1] / 0.6, 1.0 / 0.6);
      var sm = new T.Mesh(G.plane, new T.MeshBasicMaterial({ map:tex, transparent:true, depthWrite:false, toneMapped:false }));
      sm.scale.set(q[1], 1.0, 1); sm.position.set(-2.785, 2.15, q[0]); sm.rotation.y = Math.PI / 2; sm.renderOrder = 2; sm.userData.dyn = true; scene.add(sm);
      seasonFx.snow.push({ tex:tex, ph:k * 0.37, m:sm });
    });
    /* a wreath with a ring of warm lights (the left wall end is the photo wall now) */
    var wreathBulb = null;
    [[5.65, 0]].forEach(function(q){
      var wg = new T.Group(); wg.position.set(-2.77, 2.12, q[0]); wg.rotation.y = Math.PI / 2; scene.add(wg);
      var wr = new T.Mesh(new T.TorusGeometry(0.24, 0.075, 10, 28), M("#1f6a3c", { roughness:0.85 })); wr.castShadow = true; wg.add(wr);
      for (var b = 0; b < 9; b++) { var ba = b * Math.PI * 2 / 9 + 0.3; add(G.lowSph, M(b % 3 ? "#c8202f" : "#ffd36b", { roughness:0.3, metalness:0.2 }), 0.03, 0.03, 0.03, Math.cos(ba) * 0.24, Math.sin(ba) * 0.24, 0.07, wg, false); }
      var wb = wreathBulb || (wreathBulb = (function(){ var m = new T.MeshBasicMaterial({ color:"#ffd36b", toneMapped:false }); m.userData.base = new T.Color("#ffd36b"); seasonFx.bulbMats.push(m); return m; })());
      for (b = 0; b < 12; b++) { var wa = b * Math.PI * 2 / 12; glowBulb(add(G.lowSph, wb, 0.016, 0.016, 0.016, Math.cos(wa) * 0.29, Math.sin(wa) * 0.29, 0.06, wg, false), "#ffd36b"); }
      add(G.box, M("#c8202f", { roughness:0.6 }), 0.16, 0.07, 0.03, 0, -0.25, 0.08, wg, false);
      add(G.box, M("#c8202f", { roughness:0.6 }), 0.04, 0.16, 0.025, -0.04, -0.33, 0.07, wg, false).rotation.z = 0.25;
      add(G.box, M("#c8202f", { roughness:0.6 }), 0.04, 0.16, 0.025, 0.04, -0.33, 0.07, wg, false).rotation.z = -0.25;
    });
    /* renewal 8 Dec (Luis): paper snowflakes and candy canes hang under the string lights (the stockings retired) */
    var flakeM = new T.MeshBasicMaterial({ map:canvasTex(128, 128, function(g, w, h){
      g.translate(64, 64); g.strokeStyle = "#ffffff"; g.lineCap = "round";
      for (var k = 0; k < 6; k++) { g.rotate(Math.PI / 3); g.lineWidth = 7; g.beginPath(); g.moveTo(0, 0); g.lineTo(0, -56); g.stroke(); g.lineWidth = 5;
        g.beginPath(); g.moveTo(0, -24); g.lineTo(-14, -38); g.moveTo(0, -24); g.lineTo(14, -38); g.moveTo(0, -40); g.lineTo(-9, -50); g.moveTo(0, -40); g.lineTo(9, -50); g.stroke(); }
      g.fillStyle = "#9fd0ff"; g.beginPath(); g.arc(0, 0, 10, 0, Math.PI * 2); g.fill();
    }), color:0xffffff, transparent:true, side:T.DoubleSide, depthWrite:false });
    var caneR = M("#c8202f", { roughness:0.35 }), caneW = M("#f6f2ea", { roughness:0.35 }), thread = M("#bdb6a8", { roughness:1 });
    /* 10 Dec (Luis): fewer, it looked crowded over the desks */
    [0.55, 2.05, 3.25].forEach(function(z, k){
      var drop = 0.16 + 0.1 * (k % 3);
      add(G.box, thread, 0.004, drop, 0.004, -2.765, 2.98 - drop / 2, z, scene, false);
      if (k % 2 === 0) {
        var fl = new T.Mesh(G.plane, flakeM); fl.scale.setScalar(0.22); fl.position.set(-2.755, 2.98 - drop - 0.1, z); fl.rotation.y = Math.PI / 2; fl.renderOrder = 2; scene.add(fl);
      } else {
        var cg = new T.Group(); cg.position.set(-2.75, 2.98 - drop - 0.2, z); cg.rotation.y = Math.PI / 2; scene.add(cg);
        for (var c = 0; c < 6; c++) add(G.cyl, c % 2 ? caneW : caneR, 0.018, 0.03, 0.018, 0, -0.015 + c * 0.03, 0, cg, false);
        var hook = new T.Mesh(new T.TorusGeometry(0.04, 0.018, 8, 16, Math.PI), caneR); hook.position.set(-0.04, 0.165, 0); cg.add(hook);
      }
    });
    /* garland with lights along the top of the low right wall */
    stringLights([new V3(2.9, 0.9, 5.9), new V3(2.9, 0.9, 3.4), new V3(2.9, 0.9, 0.9), new V3(2.9, 0.9, -1.6), new V3(2.9, 0.9, -3.9)], 0.05, 0.32, "#1f6a3c");
    /* big red bows on the garland, gold pine cones in between */
    var bowM = M("#c8202f", { roughness:0.45 }), coneM = M("#b8862f", { roughness:0.5, metalness:0.4 });
    [4.05, -0.95].forEach(function(z){
      var bg = new T.Group(); bg.position.set(2.86, 0.9, z); bg.rotation.y = -Math.PI / 2; bg.scale.setScalar(1.4); scene.add(bg);
      add(G.lowSph, bowM, 0.06, 0.04, 0.025, -0.055, 0.01, 0, bg, false).rotation.z = 0.3;
      add(G.lowSph, bowM, 0.06, 0.04, 0.025, 0.055, 0.01, 0, bg, false).rotation.z = -0.3;
      add(G.lowSph, bowM, 0.025, 0.025, 0.025, 0, 0.01, 0.01, bg, false);
      add(G.box, bowM, 0.025, 0.1, 0.01, -0.025, -0.07, 0, bg, false).rotation.z = -0.25;
      add(G.box, bowM, 0.025, 0.1, 0.01, 0.025, -0.07, 0, bg, false).rotation.z = 0.25;
    });
    /* presents under the tree, and a few on desks */
    var gift = [["#c8202f", "#ffd36b"], ["#1f7a45", "#f2efe8"], ["#f2efe8", "#c8202f"], ["#3b6fd8", "#ffd36b"]];
    function present(parent, x, y, z, s, k, ry){
      var pg = new T.Group(); pg.position.set(x, y, z); pg.rotation.y = ry || 0; pg.scale.setScalar(s); parent.add(pg);
      add(G.box, M(gift[k % 4][0], { roughness:0.6 }), 1, 0.8, 1, 0, 0.4, 0, pg);
      add(G.box, M(gift[k % 4][1], { roughness:0.5 }), 1.02, 0.82, 0.16, 0, 0.4, 0, pg, false);
      add(G.box, M(gift[k % 4][1], { roughness:0.5 }), 0.16, 0.82, 1.02, 0, 0.4, 0, pg, false);
      add(G.sph, M(gift[k % 4][1], { roughness:0.5 }), 0.22, 0.16, 0.22, 0, 0.84, 0, pg, false);
    }
    /* this week the small tree and its presents move to the other side of the logo wall (Marissa has the corner; at
       the entrance it stood in the way to the printers) */
    var TX = MARISSA_IN ? 0.95 : -1.2, TZ = -3.72, TF = 1;
    present(scene, TX - 0.42, 0, TZ + 0.22 * TF, 0.2, 0, 0.3);
    present(scene, TX + 0.34, 0, TZ + 0.27 * TF, 0.16, 1, -0.4);
    present(scene, TX - 0.1, 0, TZ + 0.42 * TF, 0.13, 2, 0.8);
    present(scene, TX + 0.25, 0, TZ - 0.06 * TF, 0.12, 3, 0.1);
    /* a second, taller tree by the entrance */
    var tg2 = new T.Group(); tg2.position.set(1.25, 0, 5.75); tg2.scale.setScalar(1.25); scene.add(tg2);
    add(G.cyl, M("#7a2a22", { roughness:0.6 }), 0.13, 0.16, 0.13, 0, 0.08, 0, tg2);
    [[0.42, 0.5, 0.4], [0.34, 0.45, 0.72], [0.24, 0.38, 1.0]].forEach(function(q){ var c = new T.Mesh(new T.ConeGeometry(q[0], q[1], 18), green2); c.position.y = q[2]; c.castShadow = true; tg2.add(c); });
    add(G.sph, new T.MeshBasicMaterial({ color:0xffd36b, toneMapped:false }), 0.05, 0.05, 0.05, 0, 1.22, 0, tg2, false);
    var bulbs2 = SZ.bulbs.map(function(c){ var m = new T.MeshBasicMaterial({ color:c, toneMapped:false }); m.userData.base = new T.Color(c); seasonFx.bulbMats.push(m); return m; });
    seasonFx.tree2 = tg2;
    for (i = 0; i < 18; i++) { var ba2 = i * 2.1, bh2 = 0.3 + (i / 18) * 0.8, br2 = 0.4 * (1 - (bh2 - 0.25) / 1.0) + 0.02; glowBulb(add(G.lowSph, bulbs2[i % bulbs2.length], 0.025, 0.025, 0.025, Math.cos(ba2) * br2, bh2, Math.sin(ba2) * br2, tg2, false), SZ.bulbs[i % bulbs2.length]); }
    tg2.traverse(function(o){ o.userData.dyn = true; });
    /* the original small tree by the logo wall */
    /* a small tree by the logo wall */
    var tg = new T.Group(); tg.position.set(TX, 0, TZ); tg.scale.setScalar(1.3); scene.add(tg);
    var skirt = add(G.cyl, M("#b3121f", { roughness:0.9 }), 0.55, 0.02, 0.55, 0, 0.01, 0, tg, false); add(G.cyl, M("#f4f1ea", { roughness:1 }), 0.57, 0.012, 0.57, 0, 0.004, 0, tg, false);
    (function(){ var shp = new T.Shape(); for (var k = 0; k < 10; k++) { var ra = k % 2 ? 0.04 : 0.095, an = Math.PI / 2 + k * Math.PI / 5; if (k) shp.lineTo(Math.cos(an) * ra, Math.sin(an) * ra); else shp.moveTo(Math.cos(an) * ra, Math.sin(an) * ra); }
      var st = new T.Mesh(new T.ExtrudeGeometry(shp, { depth:0.02, bevelEnabled:false }), new T.MeshBasicMaterial({ color:0xffd36b, toneMapped:false })); st.position.set(0, 1.3, -0.01); tg.add(st); glowBulb(st, "#ffd36b"); })();
    add(G.cyl, M("#7a2a22", { roughness:0.6 }), 0.13, 0.16, 0.13, 0, 0.08, 0, tg);
    var green = M("#1f6a3c", { roughness:0.8 });
    [[0.42, 0.5, 0.4], [0.34, 0.45, 0.72], [0.24, 0.38, 1.0]].forEach(function(q){ var c = new T.Mesh(new T.ConeGeometry(q[0], q[1], 18), green); c.position.y = q[2]; c.castShadow = true; tg.add(c); });
    add(G.sph, new T.MeshBasicMaterial({ color:0xffd36b, toneMapped:false }), 0.05, 0.05, 0.05, 0, 1.22, 0, tg, false);
    var orn = ["#c8202f", "#d9a531", "#c8202f"];
    for (i = 0; i < 22; i++) { var oa = i * 2.4, oh = 0.35 + (i / 22) * 0.75, orad = 0.38 * (1 - (oh - 0.3) / 1.0); add(G.sph, M(orn[i % 3], { roughness:0.12, metalness:0.6 }), 0.04, 0.04, 0.04, Math.cos(oa) * orad, oh, Math.sin(oa) * orad, tg, false); }
    /* a string of lights wound around the small tree too */
    var bulbs3 = ["#ff3b3b", "#ffd36b", "#fff1c9"].map(function(c){ var m = new T.MeshBasicMaterial({ color:c, toneMapped:false }); m.userData.base = new T.Color(c); seasonFx.bulbMats.push(m); return m; });
    for (i = 0; i < 20; i++) { var la = i * 1.9 + 0.8, lh = 0.3 + (i / 20) * 0.85, lr = 0.42 * (1 - (lh - 0.25) / 1.0) + 0.03; glowBulb(add(G.lowSph, bulbs3[i % bulbs3.length], 0.022, 0.022, 0.022, Math.cos(la) * lr, lh, Math.sin(la) * lr, tg, false), "#fff1c9"); }
    /* renewal 8 Dec: a snowman greets people at the entrance, a gingerbread house on the empty desk,
       poinsettias and snow globes on some desks */
    var snowM = M("#f7f9fb", { roughness:0.9 }), coal = M("#26221f", { roughness:0.6 }), scarf = M("#c8202f", { roughness:0.9 });
    var sm = new T.Group(); sm.position.set(-1.3, 0, 5.82); sm.rotation.y = 0.5; scene.add(sm);
    add(G.sph, snowM, 0.26, 0.24, 0.26, 0, 0.23, 0, sm); add(G.sph, snowM, 0.19, 0.18, 0.19, 0, 0.61, 0, sm); add(G.sph, snowM, 0.14, 0.14, 0.14, 0, 0.9, 0, sm);
    add(G.cyl, coal, 0.13, 0.015, 0.13, 0, 1.02, 0, sm); add(G.cyl, coal, 0.085, 0.14, 0.085, 0, 1.1, 0, sm); add(G.cyl, scarf, 0.088, 0.025, 0.088, 0, 1.05, 0, sm, false);
    var nose = new T.Mesh(new T.ConeGeometry(0.022, 0.12, 10), M("#f07a1a", { roughness:0.6 })); nose.rotation.x = Math.PI / 2; nose.position.set(0, 0.9, 0.18); sm.add(nose);
    [-0.045, 0.045].forEach(function(x){ add(G.lowSph, coal, 0.016, 0.016, 0.016, x, 0.95, 0.125, sm, false); });
    [0.68, 0.6, 0.52, 0.32, 0.2].forEach(function(y, k){ add(G.lowSph, coal, 0.018, 0.018, 0.018, 0, y, k < 3 ? 0.18 : 0.245, sm, false); });
    add(G.cyl, scarf, 0.15, 0.05, 0.15, 0, 0.76, 0, sm, false); add(G.box, scarf, 0.05, 0.2, 0.02, 0.09, 0.66, 0.13, sm, false).rotation.z = 0.15;
    [-1, 1].forEach(function(sd){ var arm = add(G.cyl, M("#6b4a2e", { roughness:0.8 }), 0.012, 0.3, 0.012, sd * 0.3, 0.7, 0, sm, false); arm.rotation.z = sd * -1.0; });
    sm.traverse(function(o){ o.userData.dyn = true; });
    var gh = new T.Group(); gh.position.set(0.55, 0.762, -0.55); gh.rotation.y = 0.4; dg0.add(gh);
    var ginger = M("#b0703a", { roughness:0.8 }), icing = M("#fbf8f2", { roughness:0.6 });
    add(G.box, ginger, 0.16, 0.11, 0.13, 0, 0.055, 0, gh);
    [-1, 1].forEach(function(sd){ var rf = add(G.box, icing, 0.1, 0.012, 0.15, sd * 0.042, 0.14, 0, gh, false); rf.rotation.z = sd * -0.75; });
    add(G.box, M("#7a3e1c", { roughness:0.8 }), 0.035, 0.055, 0.004, 0, 0.028, 0.066, gh, false);
    [["#c8202f", -0.05], ["#3fb37f", 0.05]].forEach(function(q){ add(G.lowSph, M(q[0], { roughness:0.3 }), 0.012, 0.012, 0.012, q[1], 0.075, 0.067, gh, false); });
    function poinsettia(parent, x, z){
      var pg = new T.Group(); pg.position.set(x, 0.762, z); parent.add(pg);
      add(G.cyl, M("#b8862f", { roughness:0.4, metalness:0.5 }), 0.045, 0.07, 0.045, 0, 0.035, 0, pg);
      for (var k = 0; k < 7; k++) { var a = k * Math.PI * 2 / 7, lf = add(G.lowSph, M(k % 2 ? "#b3121f" : "#d8222f", { roughness:0.6 }), 0.05, 0.012, 0.022, Math.cos(a) * 0.05, 0.088, Math.sin(a) * 0.05, pg, false); lf.rotation.y = -a; }
      add(G.lowSph, M("#2f6b3a", { roughness:0.7 }), 0.06, 0.02, 0.06, 0, 0.075, 0, pg, false);
      add(G.lowSph, M("#f2c14e", { roughness:0.4 }), 0.012, 0.012, 0.012, 0, 0.098, 0, pg, false);
    }
    poinsettia(BY.carla.deskGroup, -0.62, -0.98);
    function globe(parent, x, z){
      var gg = new T.Group(); gg.position.set(x, 0.762, z); parent.add(gg);
      add(G.cyl, M("#5a3a24", { roughness:0.5 }), 0.04, 0.025, 0.04, 0, 0.0125, 0, gg);
      add(G.sph, new T.MeshStandardMaterial({ color:0xdff2ff, roughness:0.05, transparent:true, opacity:0.35, depthWrite:false }), 0.042, 0.042, 0.042, 0, 0.065, 0, gg, false);
      var t2 = new T.Mesh(new T.ConeGeometry(0.018, 0.045, 8), M("#1f6a3c")); t2.position.y = 0.06; gg.add(t2);
      add(G.cyl, M("#ffffff", { roughness:1 }), 0.035, 0.004, 0.035, 0, 0.035, 0, gg, false);
    }
    globe(BY.debbie.deskGroup, -0.55, -0.98);
    /* renewal 8 Dec, round 2 (Luis: more Christmas) */
    /* thick green garland with red and gold baubles along the top of the left wall and the logo wall corners */
    var bowRed = M("#c8101f", { roughness:0.4 }), warmB = (function(){ var m = new T.MeshBasicMaterial({ color:"#ffd98a", toneMapped:false }); m.userData.base = new T.Color("#ffd98a"); seasonFx.bulbMats.push(m); return m; })();
    var garM = M("#1d5e35", { roughness:0.95 }), baub = [M("#c8101f", { roughness:0.12, metalness:0.55 }), M("#e0b040", { roughness:0.15, metalness:0.85 }), M("#c8101f", { roughness:0.12, metalness:0.55 })];
    function garland(pts, sag){
      var path = [];
      for (var s2 = 0; s2 < pts.length - 1; s2++) for (var j = 0; j <= 12; j++) { if (j === 0 && s2 > 0) continue; var u = j / 12, q = new V3().lerpVectors(pts[s2], pts[s2 + 1], u); q.y -= sag * 4 * u * (1 - u); path.push(q); }
      var tube = new T.Mesh(new T.TubeGeometry(new T.CatmullRomCurve3(path), path.length * 2, 0.045, 7, false), garM); scene.add(tube);
      for (var b = 3; b < path.length - 1; b += 5) add(G.sph, baub[(b / 5 | 0) % 3], 0.038, 0.038, 0.038, path[b].x + (path[b].x < -2 ? 0.04 : 0), path[b].y - 0.06, path[b].z + (path[b].z < -3.9 ? 0.04 : 0), scene, false);
      for (b = 1; b < path.length - 1; b++) { var off = new V3((b % 2 ? 0.05 : -0.03) * (path[b].x < -2 ? 1 : 0), (b % 3 - 1) * 0.03, (b % 2 ? 0.05 : -0.03) * (path[b].z < -3.9 ? 1 : 0)); glowBulb(add(G.lowSph, warmB, 0.014, 0.014, 0.014, path[b].x + off.x + (path[b].x < -2 ? 0.03 : 0), path[b].y + off.y, path[b].z + off.z + (path[b].z < -3.9 ? 0.03 : 0), scene, false), "#ffd98a"); }
      for (b = 6; b < path.length - 2; b += 12) bigBow(path[b].x + (path[b].x < -2 ? 0.06 : 0), path[b].y - 0.02, path[b].z + (path[b].z < -3.9 ? 0.06 : 0), path[b].x < -2 ? Math.PI / 2 : path[b].x > 2.5 ? -Math.PI / 2 : 0, 1.6);
    }
    function bigBow(x, y, z, ry, sc){
      var bg = new T.Group(); bg.position.set(x, y, z); bg.rotation.y = ry; bg.scale.setScalar(sc); scene.add(bg);
      add(G.lowSph, bowRed, 0.06, 0.04, 0.025, -0.055, 0.01, 0, bg, false).rotation.z = 0.3;
      add(G.lowSph, bowRed, 0.06, 0.04, 0.025, 0.055, 0.01, 0, bg, false).rotation.z = -0.3;
      add(G.lowSph, bowRed, 0.025, 0.025, 0.025, 0, 0.01, 0.01, bg, false);
      add(G.box, bowRed, 0.025, 0.11, 0.01, -0.025, -0.075, 0, bg, false).rotation.z = -0.25;
      add(G.box, bowRed, 0.025, 0.11, 0.01, 0.025, -0.075, 0, bg, false).rotation.z = 0.25;
    }
    var gz = [5.9, 4.6, 3.3, 2.0, 0.7, -0.6, -1.9, -3.2, -4.0].map(function(z){ return new V3(-2.74, 3.1, z); });
    garland(gz, 0.12);
    garland([new V3(-2.7, 3.1, -4.0), new V3(-1.6, 3.1, -4.0)], 0.1);
    garland([new V3(1.6, 3.1, -4.0), new V3(2.7, 3.1, -4.0)], 0.1);
    garland([new V3(2.9, 0.97, 5.9), new V3(2.9, 0.97, 3.4), new V3(2.9, 0.97, 0.9), new V3(2.9, 0.97, -1.6), new V3(2.9, 0.97, -3.9)], 0.0);
    /* a red runner with white snowflakes down the middle aisle */
    var rug = new T.Mesh(G.plane, new T.MeshStandardMaterial({ roughness:1, map:canvasTex(256, 1024, function(g, w, h){
      g.fillStyle = "#9a948e"; g.fillRect(0, 0, w, h); g.strokeStyle = "#d8d2c8"; g.lineWidth = 10; g.strokeRect(14, 14, w - 28, h - 28); g.lineWidth = 3; g.strokeRect(30, 30, w - 60, h - 60);
      g.strokeStyle = "#c9c3b9"; g.lineCap = "round";
      for (var y = 120; y < h - 60; y += 190) { g.save(); g.translate(w / 2, y); for (var k = 0; k < 6; k++) { g.rotate(Math.PI / 3); g.lineWidth = 6; g.beginPath(); g.moveTo(0, 0); g.lineTo(0, -48); g.moveTo(0, -26); g.lineTo(-12, -38); g.moveTo(0, -26); g.lineTo(12, -38); g.stroke(); } g.restore(); }
    }) }));
    rug.rotation.x = -Math.PI / 2; rug.scale.set(1.1, 6.2, 1); rug.position.set(0.1, 0.008, 1.3); rug.receiveShadow = true; rug.userData.dyn = true; scene.add(rug);
    /* a pile of presents next to the snowman, and more under both trees */
    present(scene, -1.75, 0, 5.75, 0.24, 2, 0.4); present(scene, -1.7, 0.19, 5.78, 0.15, 0, -0.3); present(scene, -1.45, 0, 6.05, 0.16, 3, 0.9);
    present(scene, 1.65, 0, 5.55, 0.2, 0, 0.5); present(scene, 0.95, 0, 5.95, 0.17, 3, -0.6); present(scene, 1.6, 0, 6.05, 0.13, 1, 0.2);
    present(scene, TX - 0.5, 0, TZ + 0.5, 0.15, 3, -0.5); present(scene, TX + 0.55, 0, TZ + 0.1, 0.18, 2, 0.6);
    /* two nutcracker soldiers standing guard on the low right wall */
    function nutcracker(x, z, ry){
      var ng = new T.Group(); ng.position.set(x, 0.98, z); ng.rotation.y = ry; ng.scale.setScalar(0.9); scene.add(ng);
      var red = M("#c8202f", { roughness:0.5 }), blk = M("#1c1a1d", { roughness:0.5 }), gold = M("#d9a531", { roughness:0.3, metalness:0.6 }), skin = M("#f1cfae", { roughness:0.7 }), wht = M("#f4f1ea", { roughness:0.8 });
      add(G.cyl, gold, 0.07, 0.03, 0.07, 0, 0.015, 0, ng);
      add(G.cyl, blk, 0.022, 0.12, 0.022, -0.028, 0.09, 0, ng); add(G.cyl, blk, 0.022, 0.12, 0.022, 0.028, 0.09, 0, ng);
      add(G.cyl, red, 0.055, 0.13, 0.05, 0, 0.21, 0, ng); add(G.cyl, gold, 0.057, 0.015, 0.052, 0, 0.16, 0, ng, false);
      add(G.box, gold, 0.01, 0.1, 0.004, 0, 0.22, 0.05, ng, false);
      add(G.cyl, skin, 0.045, 0.07, 0.045, 0, 0.31, 0, ng); add(G.box, wht, 0.06, 0.025, 0.02, 0, 0.29, 0.04, ng, false);
      [-1, 1].forEach(function(sd){ add(G.lowSph, blk, 0.006, 0.006, 0.006, sd * 0.016, 0.325, 0.044, ng, false); add(G.cyl, red, 0.016, 0.12, 0.016, sd * 0.07, 0.2, 0, ng); });
      add(G.cyl, blk, 0.05, 0.11, 0.05, 0, 0.4, 0, ng); add(G.box, gold, 0.03, 0.03, 0.005, 0, 0.4, 0.05, ng, false);
      ng.traverse(function(o){ o.userData.dyn = true; });
    }
    nutcracker(2.88, 5.75, -Math.PI / 2); nutcracker(2.88, -3.75, -Math.PI / 2);
    /* Christmas lights around the photo TV and the two big screens by the logo */
    function frameLights(c, hw, hh, axis){
      var P = [[-hw, -hh], [-hw, hh], [hw, hh], [hw, -hh], [-hw, -hh]].map(function(q){ return axis === "x" ? new V3(c.x, c.y + q[1], c.z + q[0]) : new V3(c.x + q[0], c.y + q[1], c.z); });
      stringLights(P, 0.0, 0.16, "#1f4a2c");
    }
    frameLights(new V3(-1.95, 1.84, -3.93), 0.78, 0.46, "z");
    frameLights(new V3(1.95, 1.84, -3.93), 0.78, 0.46, "z");
    /* a Santa plush sitting next to the small tree by the logo */
    var sp = new T.Group(); sp.position.set(TX + 0.62, 0, TZ + 0.2); sp.rotation.y = -0.35; scene.add(sp);
    var sRed = M("#c8202f", { roughness:0.95 }), sWht = M("#f7f4ee", { roughness:1 }), sSkin = M("#f1cfae", { roughness:0.8 }), sBlk = M("#1c1a1d", { roughness:0.6 });
    add(G.sph, sRed, 0.15, 0.16, 0.14, 0, 0.16, 0, sp);
    add(G.cyl, sBlk, 0.152, 0.03, 0.142, 0, 0.15, 0, sp, false); add(G.box, M("#d9a531", { roughness:0.3, metalness:0.6 }), 0.05, 0.035, 0.01, 0, 0.15, 0.143, sp, false);
    add(G.cyl, sWht, 0.02, 0.14, 0.01, 0, 0.23, 0.13, sp, false);
    [-1, 1].forEach(function(sd){
      var leg = add(G.cyl, sRed, 0.045, 0.16, 0.045, sd * 0.07, 0.05, 0.13, sp); leg.rotation.x = Math.PI / 2;
      add(G.lowSph, sBlk, 0.05, 0.045, 0.06, sd * 0.07, 0.05, 0.22, sp, false);
      var arm = add(G.cyl, sRed, 0.035, 0.14, 0.035, sd * 0.16, 0.2, 0.03, sp); arm.rotation.z = sd * 0.5;
      add(G.lowSph, sWht, 0.035, 0.035, 0.035, sd * 0.2, 0.14, 0.05, sp, false);
    });
    add(G.sph, sSkin, 0.1, 0.1, 0.1, 0, 0.38, 0, sp);
    add(G.sph, sWht, 0.095, 0.09, 0.06, 0, 0.33, 0.06, sp, false);
    add(G.lowSph, M("#e88a7a", { roughness:0.6 }), 0.016, 0.016, 0.016, 0, 0.38, 0.1, sp, false);
    [-1, 1].forEach(function(sd){ add(G.lowSph, sBlk, 0.012, 0.012, 0.012, sd * 0.035, 0.41, 0.088, sp, false); });
    add(G.cyl, sWht, 0.105, 0.035, 0.105, 0, 0.45, 0, sp, false);
    var hat = new T.Mesh(new T.ConeGeometry(0.095, 0.2, 14), sRed); hat.position.set(0.02, 0.55, -0.01); hat.rotation.z = -0.35; sp.add(hat);
    add(G.lowSph, sWht, 0.03, 0.03, 0.03, 0.075, 0.63, -0.01, sp, false);
    sp.traverse(function(o){ o.userData.dyn = true; });
    /* round 4 (Luis's reference picture): light-up reindeer, stockings under the logo, big poinsettias, lanterns, lit corner trees */
    var wire = new T.MeshBasicMaterial({ color:"#ffe2a0", toneMapped:false });
    var rd = new T.Group(); rd.position.set(TX - 0.85, 0, TZ + 0.25); rd.rotation.y = 0.5; scene.add(rd);
    function rod(a, b2, r0){ var d = new V3().subVectors(b2, a), m = new T.Mesh(G.cyl, wire); m.scale.set(r0 || 0.012, d.length(), r0 || 0.012); m.position.copy(a).addScaledVector(d, 0.5); m.quaternion.setFromUnitVectors(new V3(0, 1, 0), d.normalize()); rd.add(m); }
    var body = new T.Mesh(new T.TorusGeometry(0.2, 0.012, 6, 24), wire); body.scale.set(1.2, 0.55, 1); body.position.set(0, 0.62, 0); rd.add(body);
    var body2 = body.clone(); body2.rotation.y = Math.PI / 2; body2.scale.set(0.45, 0.55, 1); rd.add(body2);
    [[-0.17, 0.08], [-0.17, -0.08], [0.17, 0.08], [0.17, -0.08]].forEach(function(q){ rod(new V3(q[0], 0.56, q[1]), new V3(q[0] * 1.1, 0, q[1])); });
    rod(new V3(0.2, 0.68, 0), new V3(0.3, 0.98, 0)); rod(new V3(0.3, 0.98, 0), new V3(0.44, 0.96, 0));
    var head = new T.Mesh(G.lowSph, wire); head.scale.set(0.07, 0.05, 0.045); head.position.set(0.34, 0.99, 0); rd.add(head);
    [-1, 1].forEach(function(sd){ rod(new V3(0.3, 1.03, sd * 0.02), new V3(0.26, 1.25, sd * 0.1)); rod(new V3(0.28, 1.15, sd * 0.06), new V3(0.36, 1.22, sd * 0.09)); rod(new V3(0.26, 1.25, sd * 0.1), new V3(0.18, 1.3, sd * 0.12)); });
    rod(new V3(-0.23, 0.66, 0), new V3(-0.3, 0.74, 0));
    rd.traverse(function(o){ o.userData.dyn = true; });
    /* stockings on a small garland under the logo: removed Dec 10 (Luis), they covered the Missions board */
    [].forEach(function(x, k){
      var sg = new T.Group(); sg.position.set(x, 1.47, -3.95); scene.add(sg);
      var col = M(k % 2 ? "#f4f1ea" : "#c8101f", { roughness:0.9 }), cuff = M(k % 2 ? "#c8101f" : "#f4f1ea", { roughness:1 });
      add(G.box, col, 0.09, 0.2, 0.03, 0, -0.12, 0, sg, false); add(G.box, col, 0.14, 0.07, 0.03, 0.025, -0.235, 0, sg, false); add(G.box, cuff, 0.1, 0.05, 0.035, 0, -0.01, 0, sg, false);
    });
    /* big poinsettias in pots */
    function bigPoin(x, z, sc){
      var pg = new T.Group(); pg.position.set(x, 0, z); pg.scale.setScalar(sc); scene.add(pg);
      add(G.cyl, M("#f4f1ea", { roughness:0.5 }), 0.16, 0.3, 0.16, 0, 0.15, 0, pg);
      add(G.lowSph, M("#2f6b3a", { roughness:0.7 }), 0.2, 0.08, 0.2, 0, 0.33, 0, pg, false);
      for (var k = 0; k < 14; k++) { var a = k * 2.4, rr = 0.08 + (k % 3) * 0.06, lf = add(G.lowSph, M(k % 2 ? "#b3121f" : "#d8222f", { roughness:0.6 }), 0.09, 0.018, 0.04, Math.cos(a) * rr, 0.38 + (k % 3) * 0.03, Math.sin(a) * rr, pg, false); lf.rotation.y = -a; lf.rotation.z = 0.25; }
      for (k = 0; k < 4; k++) add(G.lowSph, M("#f2c14e", { roughness:0.4 }), 0.02, 0.02, 0.02, Math.cos(k * 1.6) * 0.05, 0.43, Math.sin(k * 1.6) * 0.05, pg, false);
      pg.traverse(function(o){ o.userData.dyn = true; });
    }
    bigPoin(2.45, -3.7, 1.0); bigPoin(-2.4, 6.05, 0.9); bigPoin(0.55, 6.15, 0.8);
    /* lanterns with candles by the entrance */
    function lantern(x, z, sc){
      var lg = new T.Group(); lg.position.set(x, 0, z); lg.scale.setScalar(sc); scene.add(lg);
      var blk = M("#1c1a1d", { roughness:0.5, metalness:0.4 });
      add(G.box, blk, 0.2, 0.03, 0.2, 0, 0.015, 0, lg); add(G.box, blk, 0.22, 0.03, 0.22, 0, 0.37, 0, lg);
      var roof = new T.Mesh(new T.ConeGeometry(0.15, 0.1, 4), blk); roof.position.y = 0.43; roof.rotation.y = Math.PI / 4; lg.add(roof);
      [[-1, -1], [-1, 1], [1, -1], [1, 1]].forEach(function(q){ add(G.box, blk, 0.02, 0.34, 0.02, q[0] * 0.09, 0.19, q[1] * 0.09, lg, false); });
      add(G.cyl, M("#f4f1ea", { roughness:0.8 }), 0.04, 0.12, 0.04, 0, 0.09, 0, lg, false);
      var fl = new T.Mesh(G.lowSph, warmB); fl.scale.set(0.018, 0.035, 0.018); fl.position.y = 0.18; lg.add(fl); glowBulb(fl, "#ffb347");
      lg.traverse(function(o){ o.userData.dyn = true; });
    }
    /* two lit cone trees in the right corner by the logo wall */
    [[2.2, -3.45, 0.75], [2.55, -3.05, 0.55]].forEach(function(q){
      var cg = new T.Group(); cg.position.set(q[0], 0, q[1]); cg.scale.setScalar(q[2]); scene.add(cg);
      var c = new T.Mesh(new T.ConeGeometry(0.25, 0.9, 16), M("#1f6a3c", { roughness:0.8 })); c.position.y = 0.5; cg.add(c);
      add(G.cyl, M("#b8862f", { roughness:0.4, metalness:0.5 }), 0.1, 0.06, 0.1, 0, 0.03, 0, cg);
      for (var k = 0; k < 16; k++) { var hh = 0.1 + k / 16 * 0.8, rr = 0.25 * (1 - (hh - 0.05) / 0.9) + 0.01, a = k * 2.1; glowBulb(add(G.lowSph, warmB, 0.016, 0.016, 0.016, Math.cos(a) * rr, hh, Math.sin(a) * rr, cg, false), "#ffd98a"); }
      cg.traverse(function(o){ o.userData.dyn = true; });
    });
    /* warm lamps that wash the walls in colour when the office lights are off */
    /* painted pools of light (cheap): [x, y, z, width, height, colour, facing] where facing is floor, +x wall or +z wall */
    var pool = canvasTex(128, 128, function(g, w, h){ var rg = g.createRadialGradient(64, 64, 0, 64, 64, 64); rg.addColorStop(0, "rgba(255,255,255,0.9)"); rg.addColorStop(0.45, "rgba(255,255,255,0.35)"); rg.addColorStop(1, "rgba(255,255,255,0)"); g.fillStyle = rg; g.fillRect(0, 0, w, h); });
    [[-1.2, 0.012, -3.45, 2.2, 1.8, 0xffb46b, "floor"], [-1.2, 1.1, -4.02, 2.0, 2.0, 0xffb46b, "z"],
     [1.25, 0.012, 5.5, 2.4, 2.0, 0xff8a6b, "floor"], [-2.775, 2.55, 1.0, 9.5, 1.3, 0xffd08a, "x"],
     [0.0, 2.6, -4.02, 6.0, 1.2, 0xff9a7a, "z"], [2.55, 0.012, 1.0, 1.0, 9.5, 0x8affb0, "floor"]].forEach(function(q){
      var m = new T.Mesh(G.plane, new T.MeshBasicMaterial({ map:pool, color:q[5], transparent:true, opacity:0, blending:T.AdditiveBlending, depthWrite:false, toneMapped:false }));
      m.position.set(q[0], q[1], q[2]); m.scale.set(q[3], q[4], 1);
      if (q[6] === "floor") m.rotation.x = -Math.PI / 2; else if (q[6] === "x") m.rotation.y = Math.PI / 2;
      m.renderOrder = 3; m.userData.dyn = true; m.visible = false; scene.add(m); seasonFx.lamps.push(m);
    });
  }
}

/* now and then someone says the seasonal line out loud, and a neighbour answers */
function seasonTick(t, dt){
  if (!SZ) return;
  var cut = blkLvl(WT()), night = OFFICE_DARK * (1 - cut);
  for (var i = 0; i < seasonFx.bulbMats.length; i++) {
    var bm = seasonFx.bulbMats[i], tw = 0.7 + 0.3 * Math.sin(t * 2.2 + i * 2.1);
    bm.color.copy(bm.userData.base).multiplyScalar((0.32 + 0.68 * night * tw) * (1 - 0.9 * cut));
  }
  if (seasonFx.glow.length && !seasonFx.halo) {
    var gp = new Float32Array(seasonFx.glow.length * 3), gc = new Float32Array(seasonFx.glow.length * 3);
    seasonFx.glow.forEach(function(o, k){ gp[k * 3] = o.p.x; gp[k * 3 + 1] = o.p.y; gp[k * 3 + 2] = o.p.z; gc[k * 3] = o.c.r; gc[k * 3 + 1] = o.c.g; gc[k * 3 + 2] = o.c.b; });
    var gg = new T.BufferGeometry(); gg.setAttribute("position", new T.BufferAttribute(gp, 3)); gg.setAttribute("color", new T.BufferAttribute(gc, 3));
    var dot = canvasTex(64, 64, function(g, w, h){ var rg = g.createRadialGradient(32, 32, 0, 32, 32, 32); rg.addColorStop(0, "rgba(255,255,255,1)"); rg.addColorStop(0.25, "rgba(255,255,255,0.55)"); rg.addColorStop(1, "rgba(255,255,255,0)"); g.fillStyle = rg; g.fillRect(0, 0, w, h); });
    seasonFx.halo = new T.Points(gg, new T.PointsMaterial({ size:0.26, map:dot, vertexColors:true, transparent:true, opacity:0, blending:T.AdditiveBlending, depthWrite:false, toneMapped:false }));
    seasonFx.halo.userData.dyn = true; seasonFx.halo.frustumCulled = false; scene.add(seasonFx.halo);
  }
  if (seasonFx.halo) { seasonFx.halo.visible = night > 0.03; seasonFx.halo.material.opacity = night * (0.85 + 0.15 * Math.sin(t * 1.7)); }
  for (i = 0; i < seasonFx.lamps.length; i++) { var lp = seasonFx.lamps[i]; lp.visible = night > 0.03; lp.material.opacity = night * (0.55 + 0.08 * Math.sin(t * 2 + i * 1.7)); }
  for (i = 0; i < seasonFx.snow.length; i++) { var sn = seasonFx.snow[i]; sn.tex.offset.y = (t * 0.09 + sn.ph) % 1; sn.tex.offset.x = 0.04 * Math.sin(t * 0.4 + sn.ph * 5); }
  if (seasonFx.faceMat) { var fl = 0.82 + 0.18 * noise(t * 8); seasonFx.faceMat.color.setRGB(fl, 0.72 * fl, 0.38 * fl); }
  for (i = 0; i < seasonFx.bats.length; i++) {
    var b = seasonFx.bats[i], a = t * b.sp + b.ph;
    b.g.position.set(Math.sin(a) * b.rx, b.y + 0.12 * Math.sin(a * 2.3), b.cz + Math.cos(a) * b.rz);
    b.g.rotation.y = Math.atan2(Math.cos(a) * b.rx, -Math.sin(a) * b.rz);
    var fp = Math.sin(t * 15 + b.ph * 3) * 0.75;
    b.wl.rotation.z = fp; b.wr.rotation.z = -fp;
  }
  for (i = 0; i < seasonFx.mist.length; i++) {
    var ms = seasonFx.mist[i];
    ms.m.position.x = ms.x + 0.35 * Math.sin(t * 0.11 + ms.ph);
    ms.m.position.z = ms.z + 0.25 * Math.sin(t * 0.07 + ms.ph * 2);
  }
}
/* director: now and then someone says the seasonal line out loud, and a neighbour answers */
var SEASONW = { next:0, until:0, cf:0 };
function simSeason(t){
  if (!SZ) return;
  if (!SEASONW.next) SEASONW.next = t + rand(8, 18);
  if (t < SEASONW.next || t <= SEASONW.until) return;
  var CAKEDAY = EP.id === "cake" && EP.day === dayKey() && DAY.h >= 8.4 && DAY.h < 16.6;
  var COFDAY = EP.id === "coffee" && EP.day === dayKey() && DAY.h >= 8.2 && DAY.h < 16.6;
  var MUGD = (EP.id === "mug" || EP.id === "printer2") && EP.day === dayKey() && DAY.h >= 8.2 && DAY.h < 16.6;
  SEASONW.next = t + (CAKEDAY ? rand(6, 10) : MUGD ? rand(30, 50) : rand(35, 75));
  var who = PEOPLE.filter(function(q){ return q.state === "sit" && !q.guest && !(MUGD && q.remote) && visAt(q, t) && !q.chatWith && !sayAt(q, t) && !q.answering; });
  if (!who.length || teamCallNow() || chats.some(function(c){ return c.bubbles; })) return;
  var a0 = choose(who), near = who.filter(function(q){ return q !== a0 && Math.abs(q.z - a0.z) < 2.2; });
  var b0 = near.length && R() < 0.75 ? choose(near) : null;
  /* holiday small talk follows the day's weather record (the same on every screen), never a guess */
  var SW = simWx(t), wkS = SW.kind, tS = SW.temp, extra = [];
  if (wkS === "snow") extra = ["Look at that snow, so festive!", "Snow for the holidays, finally.", "It's really snowing out there!"];
  else if (wkS === "rain") extra = ["Rain? In December? Come on.", "Not exactly a white Christmas out there."];
  else if (tS !== null && tS <= -5) extra = ["It's " + tS + " out there. Hot chocolate weather.", "Too cold for snow, apparently."];
  else extra = ["Still no snow out there.", "We need some snow for the holidays."];
  var text, reply;
  if (SZ.pairs) { var pp = SZ.pairs.filter(function(x){ return CHAT_RECENT.indexOf("sz:" + x[0]) < 0; }); pp = choose(pp.length ? pp : SZ.pairs); text = pp[0]; reply = pp[1]; CHAT_RECENT.push("sz:" + text); if (CHAT_RECENT.length > 60) CHAT_RECENT.shift();
    if (R() < 0.08) { text = choose(extra); reply = choose(["Right?", "I know!", "Typical December lol"]); } }
  else { text = choose(SZ.says.concat(extra)); reply = choose(SZ.replies); }
  /* Dec 7 episode (Luis): the mystery cake is THE topic of the day, most small talk is about it */
  var hS = DAY.h;
  if (CAKEDAY) {
    var CK = EP.reveal ? [["So the cake was Allyson's!", "All day we wondered lol"], ["Best cake mystery ever.", "Case closed lol"], ["Did you get a slice in the end?", "Maybe a tiny one lol"], ["Next time, a note on the cake please lol", "Or two cakes lol"]]
      : [["Still no name on the cake?", "Nothing. Total mystery."], ["Whose cake is that?", "Nobody knows lol"], ["Has anyone tried the cake?", "Not me! Not ours lol"], ["Is the cake getting smaller?", "It's the angle lol"], ["That cake looks so good.", "Don't look at it lol"], ["I just saw the cake again.", "Still no note?"],
         ["Maybe the cake is for a meeting.", "Then why no note?"], ["Chocolate with pink roses...", "Stop it lol"], ["Who brings a cake and leaves no note?", "A mystery person lol"], ["Any news on the cake?", "Still a mystery."], ["I keep thinking about that cake.", "Same lol"], ["Should we just ask around?", "We've asked everyone lol"],
         ["Did someone take a slice?", "Not me! Not me!"], ["The cake is still the main topic, huh?", "It's a big cake lol"], ["Do you think it's a client gift?", "Then where's the card?"], ["Who's guarding the cake?", "All of us, apparently lol"],
         ["I heard there are fewer slices now.", "Nobody ate any though lol"], ["I'm not going near that cake.", "Same. Too tempting lol"], ["Cake update?", "No owner yet."], ["Maybe it's for a birthday.", "Whose though?"],
         ["Should we put a sign on the cake?", "With a question mark lol"], ["I'd love to know who brought that cake.", "You and the whole office lol"], ["Chocolate cake on a Monday...", "Best Monday mystery lol"], ["Still nobody claimed the cake?", "Not a single person."]];
    if (!EP.reveal && (a0.id === "allyson" || (b0 && b0.id === "allyson"))) CK = null;
    if (CK) { var pk = choose(CK); text = pk[0]; reply = pk[1]; if (!b0 && near.length) b0 = choose(near); SEASONW.next = t + rand(10, 20); }
  }
  /* Dec 8 episode: the empty coffee machine is the topic of the day */
  if (COFDAY && t >= (SEASONW.cf || 0)) {
    var CF = EP.reveal ? [["Coffee is back!", "Thank you, Debbie lol"], ["One button. All day lol", "The most important button lol"], ["Is that your second coffee already?", "Third lol"], ["Look at that line for coffee.", "Worth it lol"], ["We need a note on that machine.", "Push the button at the back lol"]]
      : [["Still no coffee?", "Still empty lol"], ["The coffee machine is still beeping.", "I can hear it from here lol"], ["Who knows how to change the cartridge?", "Nobody, apparently lol"], ["Is there a manual for that machine?", "In a drawer somewhere lol"],
         ["I just got hot water again.", "Hot water club lol"], ["I tried the coffee machine again.", "And?"], ["No coffee on a Tuesday...", "It's a tough one lol"], ["Did you push the big button?", "I pushed all the buttons lol"], ["Maybe it needs a break too lol", "Fair lol"], ["How many times did you go to the machine?", "I lost count lol"], ["I miss coffee.", "It's been a long morning lol"], ["Tea, anyone?", "We're all tea people today lol"], ["The coffee machine is winning today.", "Undefeated lol"],
         ["I can see the red light from here.", "Don't look at it lol"], ["Did you see the drawing on the side?", "The arrows go everywhere lol"], ["We have new cartridges, right?", "Yes, nobody knows where they go lol"], ["Coffee update?", "No coffee update lol"]];
    var CF2 = CF.filter(function(x){ return CHAT_RECENT.indexOf("cf:" + x[0]) < 0; }); if (!CF2.length) { CHAT_RECENT = CHAT_RECENT.filter(function(k){ return k.indexOf("cf:") !== 0; }); CF2 = CF; }
    var pk2 = choose(CF2); CHAT_RECENT.push("cf:" + pk2[0]); text = pk2[0]; reply = pk2[1]; if (!b0 && near.length) b0 = choose(near); SEASONW.cf = t + rand(180, 300);
  }
  /* Dec 9 episode: Olivia's lost blue mug is the topic of the day */
  var MUGDAY = EP.id === "mug" && EP.day === dayKey() && DAY.h >= 8.2 && DAY.h < 16.6;
  if (MUGDAY && t >= (SEASONW.mg || 0)) {
    var MG = EP.reveal ? [["The mug was in the dishwasher!", "The one place nobody looked lol"], ["Olivia got her mug back.", "Happy ending lol"], ["Who runs the dishwasher here?", "Apparently nobody lol"], ["Two days, two kitchen mysteries.", "Debbie solved both lol"],
         ["Did you see Olivia with her mug?", "So happy lol"], ["The dishwasher. Of course.", "Of course lol"], ["We should check the dishwasher more often.", "Every day from now on lol"], ["Mug found, case closed.", "Best ending lol"]]
      : [["Any news on Olivia's mug?", "Still missing lol"], ["Has anyone seen a blue mug?", "Not me. I looked though lol"], ["Did someone check the meeting room?", "Olivia did. No mug lol"], ["Blue with a white handle, right?", "That's the one."],
         ["I checked my desk again.", "Me too. Nothing lol"], ["Where could a mug even go?", "Good question lol"], ["Olivia's using a paper cup today.", "Poor Olivia lol"], ["Mug update?", "No mug update lol"], ["Maybe it went home with someone.", "Lucky mug lol"],
         ["I keep looking for blue mugs now.", "Same lol"], ["Did anyone check the printers?", "Debbie did. Only paper lol"], ["Yesterday the machine, today the mug.", "Classic week lol"], ["Is the mug still missing?", "Still missing lol"],
         ["Did anyone look in the drying rack?", "Erica did. Spoons only lol"], ["Olivia's been searching all morning.", "We all have lol"], ["Is it under the counter maybe?", "Carla looked. Paper towels lol"], ["A blue mug can't just vanish.", "This one did lol"],
         ["I asked around about the mug.", "Nobody knows lol"], ["Should we make a lost mug poster?", "With a photo lol"], ["What colour was the handle again?", "White. Blue mug, white handle."], ["Someone said it has a tiny chip.", "It has character lol"],
         ["Every time I see blue I think it's the mug.", "Same lol"], ["Did you look on the windowsill?", "Twice lol"], ["I bet it's somewhere obvious.", "They always are lol"], ["Mugs don't walk away, right?", "This one did lol"],
         ["The mug search is going strong.", "Whole office on it lol"], ["I'd recognise that mug anywhere.", "Then find it lol"], ["Maybe it's in a desk drawer.", "Everyone checked lol"], ["Lost mug, day one.", "Hopefully the only day lol"]];
    /* Olivia never asks about her own mug: someone else talks, and a nearby non-Olivia answers */
    if (a0.id === "olivia") { var nonO = who.filter(function(q){ return q.id !== "olivia"; }); if (nonO.length) a0 = choose(nonO); }
    if (b0 && (b0.id === "olivia" || b0 === a0)) { var nb = near.concat(who).filter(function(q){ return q.id !== "olivia" && q !== a0; }); b0 = nb.length ? choose(nb) : null; }
    if (a0.id === "olivia") MG = MG.filter(function(x){ return !/Olivia|mug/i.test(x[0] + x[1]); });
    var MG2 = MG.filter(function(x){ return CHAT_RECENT.indexOf("mg:" + x[0]) < 0; }); if (!MG2.length) { CHAT_RECENT = CHAT_RECENT.filter(function(k){ return k.indexOf("mg:") !== 0; }); MG2 = MG; }
    var pk3 = choose(MG2); CHAT_RECENT.push("mg:" + pk3[0]); text = pk3[0]; reply = pk3[1]; if (!b0) { var nb2 = near.filter(function(q){ return q.id !== "olivia" && q !== a0; }); if (nb2.length) b0 = choose(nb2); } SEASONW.mg = t + rand(45, 70);
  }
  /* Dec 10 episode: the printer is down again, the topic of the day */
  var PR2DAY = EP.id === "printer2" && EP.day === dayKey() && DAY.h >= 8.2 && DAY.h < 16.6;
  if (PR2DAY && t >= (SEASONW.pr || 0)) {
    var PRL = EP.flood ? [["The printer works!", "And it printed last week too lol"], ["Four hundred brochures now.", "Very prepared lol"], ["Did Carla get her certificates?", "At the very bottom lol"], ["214 jobs. All at once.", "Poor printer lol"],
         ["My printout from nine finally came out.", "Seven hours later lol"], ["Should we put a sign on the printer?", "Please don't send 214 jobs lol"], ["Same time next Thursday?", "Please no lol"], ["Sam saved us again.", "Two weeks in a row lol"]]
      : [["Is the printer still orange?", "Still orange lol"], ["Didn't Sam fix it last week?", "He did. It lasted a week lol"], ["Printer update?", "No printer update lol"], ["I sent one page. One.", "Still inside lol"],
         ["Déjà vu, right?", "Same printer, same light lol"], ["Did anyone get a printout today?", "Not a single page lol"], ["I can see the orange light from here.", "Don't look at it lol"], ["Carla needs those certificates.", "Poor Carla lol"],
         ["Maybe the printer hates Thursdays.", "Relatable lol"], ["Is it warming up again?", "Forever warming up lol"], ["Tray 5? We don't have a tray 5.", "That's what I said lol"], ["Who's calling Sam?", "Carla already did lol"],
         ["How many trips to the printer today?", "I lost count lol"], ["Did you try turning it off and on?", "Debbie did. And talked to it lol"], ["The printer is winning again.", "Two weeks undefeated lol"], ["Should we write the certificates by hand?", "Not with my handwriting lol"],
         ["The upstairs printer?", "They're using ours lol"], ["What does the screen say now?", "Warming up lol"], ["Last week the brochures, this week the certificates.", "Classic December lol"], ["I'm not even sending anything today.", "Smart lol"]];
    if (DAY.h >= 13.4 && !EP.flood) PRL = PRL.concat([["214 jobs in the queue??", "Someone is printing a book lol"], ["Is Sam still at the printer?", "Clearing the queue lol"], ["What if it prints everything at once?", "Stand back lol"]]);
    var PR3 = PRL.filter(function(x){ return CHAT_RECENT.indexOf("pr:" + x[0]) < 0; }); if (!PR3.length) { CHAT_RECENT = CHAT_RECENT.filter(function(k){ return k.indexOf("pr:") !== 0; }); PR3 = PRL; }
    var pk4 = choose(PR3); CHAT_RECENT.push("pr:" + pk4[0]); text = pk4[0]; reply = pk4[1]; if (!b0 && near.length) b0 = choose(near); SEASONW.pr = t + rand(45, 70);
  }
  sayLater(a0, text, t, 2.4);
  if (b0) sayLater(b0, reply, t + 3.6, 2.4);
  SEASONW.until = t + (b0 ? 7.2 : 3.8);
}
function seasonDue(t){ return !SZ ? Infinity : !SEASONW.next ? t + 1 : Math.max(SEASONW.next, SEASONW.until + 0.001); }
buildSeason();
/* ---------- small mishaps: rare, short and harmless ----------
   Every couple of minutes at most, one of: a cat strolls in front of a remote colleague's camera, a book slides off
   the wall shelf, a cup tips over on a desk, or someone leans back too far on their chair and catches themselves. */
var SAYS = [];
/* visitors from outside the team are shown only as a name: no chat, no lines, no profile (no permission to portray them) */
function sayLater(p, text, t0, dur){ if (p && p.guest) return; SAYS.push({ p:p, text:text, t0:t0, t1:t0 + dur + 1.2 }); }
/* director: drop lines that are over */
function simSays(t){ for (var i = SAYS.length - 1; i >= 0; i--) if (t > SAYS[i].t1 + 2) SAYS.splice(i, 1); }
var MISHAP = { next:0, cur:null, book:null, puddle:null, shown:null };
/* our first place pumpkin: a carousel with an orange and black striped pumpkin roof, bats on top, a carved pumpkin base
   and little ghosts spinning around the pole, on a wall shelf with a gold "1st place" plaque */
var TROPHY = null;
function buildPumpkinTrophy(){
  var sh = new T.Group(); sh.position.set(-2.79, 1.74, 0.55); scene.add(sh);
  add(G.box, M("#2b2420", { roughness:0.5 }), 0.3, 0.03, 0.62, 0.15, 0, 0, sh);
  add(G.box, metalDark, 0.16, 0.06, 0.015, 0.08, -0.045, -0.24, sh, false);
  add(G.box, metalDark, 0.16, 0.06, 0.015, 0.08, -0.045, 0.24, sh, false);
  var tg = new T.Group(); tg.position.set(0.15, 0.015, 0); tg.rotation.y = Math.PI / 2; tg.scale.setScalar(1.25); sh.add(tg);
  /* striped skin shared by the roof and the base */
  var stripes = canvasTex(256, 64, function(g, w, h){
    var n = 12, sw = w / n;
    for (var i = 0; i < n; i++) {
      var gr = g.createLinearGradient(i * sw, 0, (i + 1) * sw, 0);
      var c = i % 2 ? ["#120f0e", "#2a2422", "#120f0e"] : ["#b4500f", "#f08a2c", "#b4500f"];
      gr.addColorStop(0, c[0]); gr.addColorStop(0.5, c[1]); gr.addColorStop(1, c[2]);
      g.fillStyle = gr; g.fillRect(i * sw, 0, sw + 1, h);
    }
  });
  var skin = new T.MeshStandardMaterial({ map:stripes, roughness:0.45 });
  var orange = M("#e8731c", { roughness:0.5 }), black = M("#151211", { roughness:0.5 }), white = M("#f6f4ef", { roughness:0.6 });
  /* black plinth with the gold plaque */
  add(G.box, black, 0.28, 0.035, 0.24, 0, 0.0175, 0, tg);
  var plaque = canvasTex(256, 96, function(g, w, h){
    var gr = g.createLinearGradient(0, 0, w, h); gr.addColorStop(0, "#f6d67a"); gr.addColorStop(0.5, "#c99a2e"); gr.addColorStop(1, "#f3cf6a");
    g.fillStyle = gr; g.fillRect(0, 0, w, h);
    g.strokeStyle = "#7a5a14"; g.lineWidth = 4; g.strokeRect(6, 6, w - 12, h - 12);
    g.fillStyle = "#4a3608"; g.textAlign = "center"; g.textBaseline = "middle";
    g.font = "800 44px " + FONT; g.fillText("1st PLACE", w / 2, h / 2 - 6);
    g.font = "600 16px " + FONT; g.fillText("PUMPKIN CONTEST", w / 2, h / 2 + 28);
  });
  var pl = new T.Mesh(G.plane, new T.MeshStandardMaterial({ map:plaque, roughness:0.3, metalness:0.6 }));
  pl.scale.set(0.2, 0.075, 1); pl.position.set(0, 0.07, 0.121); tg.add(pl);
  add(G.box, black, 0.22, 0.09, 0.02, 0, 0.07, 0.11, tg, false);
  /* carved pumpkin base: a striped bowl with a zigzag rim */
  var bowlGeo = new T.SphereGeometry(1, 24, 12, 0, Math.PI * 2, Math.PI * 0.42, Math.PI * 0.58);
  var bowl = new T.Mesh(bowlGeo, skin); bowl.scale.set(0.12, 0.085, 0.12); bowl.position.y = 0.035 + 0.085 * 0.97; tg.add(bowl);
  var inner = new T.Mesh(new T.CircleGeometry(1, 24), M("#c9611a", { roughness:0.7 })); inner.rotation.x = -Math.PI / 2; inner.scale.setScalar(0.112); inner.position.y = bowl.position.y + 0.02; tg.add(inner);
  var spike = new T.ConeGeometry(0.018, 0.035, 4);
  for (var i = 0; i < 16; i++) {
    var a = i / 16 * Math.PI * 2, c = new T.Mesh(spike, i % 2 ? black : orange);
    c.position.set(Math.cos(a) * 0.112, bowl.position.y + 0.035, Math.sin(a) * 0.112); c.rotation.y = -a; tg.add(c);
  }
  /* a candle glowing inside, brighter at night */
  var candle = new T.MeshBasicMaterial({ color:"#ffb347", toneMapped:false });
  glowBulb(add(G.sph, candle, 0.02, 0.025, 0.02, 0, bowl.position.y + 0.035, 0, tg, false), "#ffb347");
  /* the pole */
  add(G.cyl, black, 0.012, 0.24, 0.012, 0, bowl.position.y + 0.14, 0, tg, false);
  /* the striped pumpkin roof, scalloped edge, curly stem */
  var roofY = bowl.position.y + 0.26;
  var roof = new T.Mesh(new T.SphereGeometry(1, 24, 12, 0, Math.PI * 2, 0, Math.PI * 0.5), skin);
  roof.scale.set(0.15, 0.12, 0.15); roof.position.y = roofY; roof.castShadow = true; tg.add(roof);
  var under = new T.Mesh(new T.CircleGeometry(1, 24), black); under.rotation.x = Math.PI / 2; under.scale.setScalar(0.15); under.position.y = roofY - 0.001; tg.add(under);
  var drop = new T.ConeGeometry(0.03, 0.05, 6);
  for (i = 0; i < 12; i++) {
    var a2 = (i + 0.5) / 12 * Math.PI * 2, d = new T.Mesh(drop, i % 2 ? black : orange);
    d.position.set(Math.cos(a2) * 0.142, roofY - 0.02, Math.sin(a2) * 0.142); d.rotation.x = Math.PI; tg.add(d);
  }
  var stem = add(G.cyl, M("#6b5a2e", { roughness:0.8 }), 0.016, 0.07, 0.016, 0.005, roofY + 0.145, 0, tg, false); stem.rotation.z = -0.25;
  /* two bats perched on the roof */
  [[-0.06, 0.04, 0.5], [0.07, -0.03, -0.6]].forEach(function(q){
    var bg = new T.Group(); bg.position.set(q[0], roofY + 0.11, q[1]); bg.rotation.y = q[2]; tg.add(bg);
    add(G.sph, black, 0.016, 0.022, 0.014, 0, 0.02, 0, bg, false);
    add(G.sph, black, 0.012, 0.012, 0.012, 0, 0.048, 0, bg, false);
    [-1, 1].forEach(function(sd){
      var wing = add(G.box, black, 0.075, 0.045, 0.004, sd * 0.045, 0.04, 0, bg, false); wing.rotation.z = sd * 0.45;
      var tip = add(G.box, black, 0.035, 0.03, 0.004, sd * 0.09, 0.07, 0, bg, false); tip.rotation.z = sd * 0.9;
      var ear = add(G.box, black, 0.006, 0.012, 0.004, sd * 0.006, 0.062, 0, bg, false); ear.rotation.z = -sd * 0.3;
    });
  });
  /* the carousel: ghosts hanging from the roof on threads, going round and round */
  var spin = new T.Group(); spin.position.y = 0; tg.add(spin);
  var thread = M("#d8d8d8", { roughness:0.6 }), eye = M("#151211", { roughness:0.4 });
  for (i = 0; i < 6; i++) {
    var a3 = i / 6 * Math.PI * 2, gx = Math.cos(a3) * 0.1, gz = Math.sin(a3) * 0.1, gy = bowl.position.y + 0.075 + (i % 2) * 0.03;
    add(G.cyl, thread, 0.0015, roofY - gy - 0.03, 0.0015, gx, (roofY + gy + 0.03) / 2, gz, spin, false);
    var gh = new T.Group(); gh.position.set(gx, gy, gz); gh.rotation.y = -a3 + Math.PI / 2; spin.add(gh);
    add(G.sph, white, 0.022, 0.026, 0.022, 0, 0.012, 0, gh, false);
    var sk = new T.Mesh(new T.CylinderGeometry(0.6, 1, 1, 12, 1, true), white); sk.scale.set(0.026, 0.04, 0.026); sk.position.y = -0.008; gh.add(sk);
    add(G.sph, eye, 0.004, 0.006, 0.003, -0.008, 0.017, 0.02, gh, false);
    add(G.sph, eye, 0.004, 0.006, 0.003, 0.008, 0.017, 0.02, gh, false);
  }
  mergeStatic(spin);
  mergeStatic(tg, [spin]);
  sh.traverse(function(o){ o.userData.dyn = true; });
  TROPHY = { spin:spin, tg:tg, sh:sh, base:tg.position.clone(), rot:tg.rotation.clone() };
}
function buildMishaps(){
  /* a small wall shelf between Debbie's heater and the photo TV */
  var shelfG = new T.Group(); shelfG.position.set(-2.79, 1.52, 1.72); scene.add(shelfG);
  add(G.box, oakMat, 0.2, 0.025, 0.5, 0.1, 0, 0, shelfG);
  add(G.box, metalDark, 0.12, 0.05, 0.015, 0.06, -0.035, -0.2, shelfG, false);
  add(G.box, metalDark, 0.12, 0.05, 0.015, 0.06, -0.035, 0.2, shelfG, false);
  [["#3b6ea8", 0.16, -0.19], ["#e2ac2f", 0.14, -0.16], ["#2a9d8f", 0.17, -0.13]].forEach(function(b){ add(G.box, M(b[0], { roughness:0.7 }), 0.12, b[1], 0.026, 0.1, 0.0125 + b[1] / 2, b[2], shelfG, false); });
  add(G.cyl, M("#f4f2ee", { roughness:0.5 }), 0.035, 0.07, 0.035, 0.1, 0.048, 0.18, shelfG, false);
  var book = new T.Group(); scene.add(book);
  add(G.box, M("#b83c4c", { roughness:0.7 }), 0.12, 0.17, 0.028, 0, 0.085, 0, book, false);
  add(G.box, M("#f4f1ea", { roughness:0.8 }), 0.112, 0.16, 0.02, 0.005, 0.085, 0, book, false);
  book.traverse(function(o){ o.userData.dyn = true; });
  MISHAP.book = { g:book, home:new V3(-2.69, 1.5325, 1.77), land:new V3(-1.82, 0.014, 1.7) };
  book.position.copy(MISHAP.book.home);
  /* the spill puddle, moved to whichever desk needs it */
  var pd = new T.Mesh(new T.CircleGeometry(1, 28), new T.MeshStandardMaterial({ color:0x86bde6, roughness:0.05, metalness:0.1, transparent:true, opacity:0.7, depthWrite:false }));
  pd.rotation.x = -Math.PI / 2; pd.renderOrder = 2; pd.visible = false; pd.userData.dyn = true;
  MISHAP.puddle = pd;
}
function buildCat(rs){
  var g = new T.Group(), fur = M("#d08a47", { roughness:0.9 }), dark = M("#8a5426", { roughness:0.9 }), eye = M("#20251c", { roughness:0.3 });
  add(G.sph, fur, 0.17, 0.075, 0.07, 0, 0, 0, g, false);
  var head = new T.Group(); head.position.set(0.17, 0.06, 0); g.add(head);
  add(G.sph, fur, 0.065, 0.058, 0.062, 0, 0, 0, head, false);
  [-1, 1].forEach(function(s){
    var ear = new T.Mesh(new T.ConeGeometry(0.024, 0.05, 4), dark); ear.position.set(-0.005, 0.06, s * 0.032); ear.rotation.x = s * 0.25; head.add(ear);
    add(G.sph, eye, 0.009, 0.012, 0.006, 0.054, 0.012, s * 0.024, head, false);
  });
  var tail = new T.Group(); tail.position.set(-0.16, 0.02, 0); g.add(tail);
  add(G.limb, dark, 0.014, 0.2, 0.014, 0, 0, 0, tail, false).rotation.z = -2.5;
  var legs = [];
  [[0.1, 1], [0.1, -1], [-0.1, 1], [-0.1, -1]].forEach(function(q){ var l = add(G.limb, fur, 0.02, 0.1, 0.02, q[0], -0.03, q[1] * 0.035, g, false); legs.push(l); });
  g.visible = false; rs.add(g);
  return { g:g, head:head, tail:tail, legs:legs };
}
function nearestSitter(x, z, not){
  var best = null, bd = 1e9;
  PEOPLE.forEach(function(q){ if (q === not || q.state !== "sit" || !visAt(q, WT()) || q.chatWith) return; var d = Math.hypot(q.seat.x - x, q.seat.z - z); if (d < bd) { bd = d; best = q; } });
  return best;
}
function startMishap(kind, t){
  var m = { kind:kind, t0:t };
  if (kind === "cat") {
    var rp = REMOTE.filter(function(q){ return !(DAY.closed || DAY.h >= 17 || DAY.h < arriveH(q)); });
    if (!rp.length) return false;
    m.p = choose(rp); m.cat = m.p.cat; m.dir = R() < 0.5 ? 1 : -1; m.dur = 4.2;
    logEvent("cat", m.p, t);
    sayLater(m.p, choose(["Sorry, that's my cat!", "Someone wants to join the call.", "Meet my coworker, she runs the place."]), t + 1.6, 3.2);
  } else if (kind === "book") {
    if (MISHAP.book.down) return false;
    m.dur = 1.6; MISHAP.book.down = true;
    var w = nearestSitter(-2.4, 1.8);
    logEvent("book", w, t);
    if (w) { sayLater(w, choose(["Whoa! The shelf strikes again.", "Was that the shelf? I'll grab it in a sec.", "That book jumped. I saw it."]), t + 1.3, 3); startAct(w, "turn", t + 1.0, 3); }
  } else if (kind === "spill") {
    /* left row only: on the right row the cups sit behind the monitors from the usual view */
    var who = PEOPLE.filter(function(q){ return q.side < 0 && q.state === "sit" && visAt(q, t) && !q.chatWith && !q.answering && q.cup; });
    if (!who.length) return false;
    m.p = choose(who); m.dur = 18; m.cup = m.p.cup; m.wipeAt = t + 2.6;
    sayLater(m.p, "Oops! There goes my " + drinkOf(m.p) + ".", t + 0.7, 3);
    logEvent("spill", m.p, t);
    startAct(m.p, "point", t + 0.5, 2.0);
  } else if (kind === "restart") {
    /* the computer has to restart for updates: black screen, a spinner, a percentage that crawls, and a bored wait */
    /* left row only: those screens face the usual view */
    var rc = PEOPLE.filter(function(q){ return q.side < 0 && q.state === "sit" && visAt(q, t) && !q.remote && !q.guest && !q.chatWith && !q.answering && !q.trip && !(standW(q, t) > 0) && LIVE_SCREENS.some(function(s2){ return s2.desk === q.deskGroup; }); });
    if (!rc.length) return false;
    m.p = choose(rc); m.dur = rand(55, 85); m.stage = -1;
    m.p.restartT0 = t; m.p.restartUntil = t + m.dur; m.p.typeOn = false; m.p.mouseOn = false;
    m.p.decideAt = Math.max(m.p.decideAt || 0, t + m.dur + 4);
    logEvent("restart", m.p, t);
    sayLater(m.p, choose(["Ugh, my computer wants to restart.", "Seriously? Updates right now?", "Restarting. Again.", "Great, my laptop just decided to update."]), t + 0.4, 3);
    var rn = nearestSitter(m.p.seat.x, m.p.seat.z, m.p);
    if (rn && Math.abs(rn.z - m.p.z) < 2.4) sayLater(rn, choose(["Updates again? Mine did that yesterday.", "Perfect time for a break.", "Go get a " + drinkOf(m.p) + " lol"]), t + 3.6, 2.8);
  } else if (kind === "chair") {
    var cand = PEOPLE.filter(function(q){ return q.state === "sit" && visAt(q, t) && !q.chatWith && !q.answering && !q.act && !(standW(q, t) > 0); });
    if (!cand.length) return false;
    m.p = choose(cand); m.dur = 2.4;
    startAct(m.p, "wobble", t, m.dur);
    logEvent("chair", m.p, t);
    sayLater(m.p, choose(["Whoa! Almost lost it there.", "Nope, I'm fine. Totally meant that.", "This chair has opinions."]), t + 0.9, 3);
    var nb = nearestSitter(m.p.seat.x, m.p.seat.z, m.p);
    if (nb && Math.abs(nb.z - m.p.z) < 2.2) sayLater(nb, choose(["Careful!", "Smooth.", "Nice save!"]), t + 2.6, 2.4);
  }
  MISHAP.cur = m;
  return true;
}
var _cupPivot = new V3();
/* the last one in the office: now and then they say something about how quiet it got */
var ALONE = { next:0, said:[] };
function aloneTick(t){
  if (t < ALONE.next) return;
  ALONE.next = t + rand(45, 90);
  var here = PEOPLE.filter(function(q){ return !q.guest && !q.remote && visAt(q, t) && (q.state === "sit" || q.state === "walk"); });
  if (here.length !== 1 || DAY.closed) return;
  var p = here[0];
  if (p.state !== "sit" || p.chatWith || p.answering || sayAt(p, t) || teamCallNow()) return;
  var late = DAY.h >= 17, L = [
    "It's so quiet in here.", "Hello? Anyone?", "Just me and the plants now.", "Everyone left without me lol",
    "I can hear the fridge from here.", "Honestly, I love the quiet.", "Last one in again.", "Okay, I'm talking to myself now.",
    late ? "Who turned off half the lights? Oh right, everyone went home." : "Where did everybody go?",
    late ? "Five more minutes and I'm out of here." : "Very peaceful today."
  ].filter(function(x){ return ALONE.said.indexOf(x) < 0; });
  if (!L.length) { ALONE.said = []; return; }
  var line = choose(L); ALONE.said.push(line);
  sayLater(p, line, t + 0.3, 3.2);
}
/* director: when something small goes wrong, to whom, and what they do about it */
function simMishaps(t){
  simSays(t);
  aloneTick(t);
  var m = MISHAP.cur;
  if (!m) {
    /* rare on purpose: something small every 10 to 25 minutes, a spilled coffee maybe once every couple of hours */
    if (!MISHAP.next) MISHAP.next = t + rand(240, 900);
    if (t > MISHAP.next && !teamCallNow()) {
      MISHAP.next = t + rand(600, 1500);
      startMishap(choose(["cat", "cat", "cat", "cat", "book", "book", "chair", "chair", "spill", "restart", "restart"]), t);
    }
    if (MISHAP.book.down && t > MISHAP.book.backAt) MISHAP.book.down = false;
    return;
  }
  var u = t - m.t0;
  /* grab napkins and wipe the desk */
  if (m.kind === "spill" && m.wipeAt && t >= m.wipeAt) { m.wipeAt = 0; if (m.p.state === "sit" && !m.p.chatWith && (!m.p.act || m.p.act.n === "point")) startAct(m.p, "wipe", t, 5.5); }
  if (m.kind === "restart") {
    var rp2 = m.p;
    /* someone came to talk, or they left: the restart keeps going on its own, the waiting stops */
    var busy = rp2.chatWith || rp2.answering || rp2.state !== "sit";
    rp2.typeOn = false; rp2.mouseOn = false;
    var st = Math.floor(u / 7);
    if (!busy && st !== m.stage && u < m.dur) {
      m.stage = st;
      startAct(rp2, ["chin", "leanBack", "chin", "yawn", "leanBack", "chin", "phone", "chin", "leanBack", "yawn", "chin", "leanBack"][st % 12], t, st % 12 === 3 || st % 12 === 9 ? 2.6 : 6.6);
      if (st === 2) sayLater(rp2, choose(["Come on, come on...", "Why is this taking so long?", "I could have made a tea by now."]), t + 0.5, 2.8);
      if (st === 5) sayLater(rp2, choose(["Still at " + Math.round(clamp(u / m.dur, 0, 1) * 70 + 20) + "%...", "It's been stuck on this number forever.", "Don't turn off your computer. Okay, okay."]), t + 0.5, 2.8);
    }
    if (u >= m.dur) {
      rp2.restartUntil = 0; rp2.act = null; rp2.typeOn = true;
      sayLater(rp2, choose(["Finally! Now, where was I?", "We're back. Everything's still open, right?", "Okay, it's back. Phew."]), t + 0.6, 3);
    }
  }
  if (u >= m.dur) { if (m.kind === "book") MISHAP.book.backAt = t + 40; MISHAP.cur = null; }
}
/* drawing: the cat on the call, the book sliding off the shelf, the cup tipping over */
function renderMishaps(t, dt){
  var m = MISHAP.cur, S = MISHAP.shown, B = MISHAP.book;
  if (S && S !== m) {
    if (S.kind === "cat" && S.cat) S.cat.g.visible = false;
    if (S.kind === "spill" && S.cup) { S.cup.rotation.z = 0; S.cup.position.set(-0.62, 0.81, -0.5); MISHAP.puddle.visible = false; }
    MISHAP.shown = null;
  }
  if (!m || m.kind !== "book") {
    if (B.down) { B.g.position.copy(B.land); B.g.rotation.set(-Math.PI / 2, 0, -0.5); }
    else { B.g.position.copy(B.home); B.g.rotation.set(0, 0, 0); }
  }
  if (!m) return;
  if (MISHAP.shown !== m) {
    MISHAP.shown = m;
    if (m.kind === "cat") m.cat.g.visible = true;
    if (m.kind === "spill") { MISHAP.puddle.position.set(-0.5, 0.7635, -0.5); MISHAP.puddle.scale.setScalar(0.001); MISHAP.puddle.visible = true; m.p.deskGroup.add(MISHAP.puddle); }
  }
  var u = t - m.t0, k = clamp(u / m.dur, 0, 1);
  if (m.kind === "cat") {
    var c = m.cat;
    c.g.position.set(m.dir * lerp(-0.55, 0.55, k), 1.1 + 0.012 * Math.abs(Math.sin(u * 9)), 1.0);
    c.g.rotation.y = m.dir > 0 ? 0 : Math.PI;
    c.head.rotation.y = -0.9 * bump(k, 0.35, 0.6, 0.08);
    c.tail.rotation.x = 0.4 * Math.sin(u * 3);
    for (var i = 0; i < 4; i++) c.legs[i].rotation.z = 0.45 * Math.sin(u * 9 + (i % 2 ? 0 : Math.PI) + (i > 1 ? Math.PI : 0));
  } else if (m.kind === "book") {
    var g = B.g;
    if (u < 0.5) { g.position.copy(B.home); g.position.x += 0.06 * ease(u / 0.5); g.rotation.z = -0.25 * ease(u / 0.5); }
    else {
      var f = clamp((u - 0.5) / 0.75, 0, 1);
      g.position.lerpVectors(B.home, B.land, f); g.position.x = lerp(B.home.x + 0.06, B.land.x, f);
      g.position.y = lerp(B.home.y, B.land.y, f * f) + (f >= 1 ? 0.03 * Math.max(0, Math.sin((u - 1.25) * 14)) * Math.exp(-(u - 1.25) * 8) : 0);
      g.rotation.z = lerp(-0.25, -0.5, ease(f)); g.rotation.x = -Math.PI / 2 * ease(f);
    }
  } else if (m.kind === "spill") {
    /* tip over the outer base edge, lie there, then get set back up near the end */
    var tip = ease(u / 0.45) * (1 - ease((u - (m.dur - 1.2)) / 0.6)), cup = m.cup, ang = tip * Math.PI / 2;
    _cupPivot.set(-0.58, 0.76, -0.5);
    cup.rotation.z = -ang;
    cup.position.set(_cupPivot.x + (-0.04) * Math.cos(ang) + 0.05 * Math.sin(ang), _cupPivot.y + 0.04 * Math.sin(ang) + 0.05 * Math.cos(ang), _cupPivot.z);
    var pu = MISHAP.puddle, grow = ease((u - 0.3) / 1.6) * (1 - ease((u - (m.dur - 2.5)) / 2.0));
    pu.position.set(-0.46, 0.7635, -0.49); pu.scale.set(0.001 + 0.16 * grow, 0.001 + 0.11 * grow, 1);
  }
}
buildMishaps();
buildPumpkinTrophy();

/* focus ring */
var ringMat = new T.MeshBasicMaterial({ color:0xe31837, transparent:true, opacity:0.85, toneMapped:false, depthWrite:false });
var focusRing = new T.Mesh(new T.RingGeometry(0.46, 0.54, 48), ringMat);
focusRing.rotation.x = -Math.PI / 2; focusRing.visible = false; scene.add(focusRing);



/* ---------- merge static furniture by material: hundreds of draw calls become a few dozen ---------- */
flames.forEach(function(f){ f.m.userData.dyn = true; });
heatMotes.forEach(function(h){ h.m.userData.dyn = true; });
focusRing.userData.dyn = true;
/* ---------- props for everyday life ---------- */
/* the office ghost: late at night, with nobody around, and only once in a long while. ?ghost=1 calls it now */
var TEAMCALL = { on:false, next:0, speaker:null, said:{} };
var GHOST = { g:null, on:false, next:0, d:0, want:/[?&]ghost=1/.test(location.search || "") };
window.__ghost = GHOST;
var GHOST_PATH = [new V3(6.6, 0, 7.0), new V3(0.1, 0, 7.0), new V3(0.1, 0, 2.2), new V3(0.1, 0, -3.6), new V3(-1.6, 0, -4.4)];
function ghostBuild(){
  var g = new T.Group(), pts = [], i;
  /* a sheet: round head, body widening a little to a ragged hem */
  for (i = 0; i <= 10; i++) { var a = i / 10 * Math.PI / 2; pts.push(new T.Vector2(0.26 * Math.sin(a) + 0.001, 0.82 + 0.26 * Math.cos(a))); }
  pts.push(new T.Vector2(0.29, 0.5)); pts.push(new T.Vector2(0.33, 0.2)); pts.push(new T.Vector2(0.36, 0.0));
  var geo = new T.LatheGeometry(pts, 28), pos = geo.attributes.position, v = new T.Vector3();
  for (i = 0; i < pos.count; i++) { v.fromBufferAttribute(pos, i); if (v.y < 0.05) pos.setY(i, v.y + 0.07 * Math.sin(Math.atan2(v.z, v.x) * 6)); }
  geo.computeVertexNormals();
  var mat = new T.MeshBasicMaterial({ color:0xe8f0ff, transparent:true, opacity:0, depthWrite:false, side:T.DoubleSide, toneMapped:false, fog:false });
  var body = new T.Mesh(geo, mat); g.add(body);
  var eyeM = new T.MeshBasicMaterial({ color:0x05070c, transparent:true, opacity:0, depthWrite:false, toneMapped:false, fog:false });
  [-0.085, 0.085].forEach(function(x){ var e = new T.Mesh(new T.SphereGeometry(0.035, 10, 8), eyeM); e.scale.set(1, 1.5, 0.5); e.position.set(x, 0.9, 0.245); g.add(e); });
  var mouth = new T.Mesh(new T.SphereGeometry(0.03, 10, 8), eyeM); mouth.scale.set(1, 1.3, 0.4); mouth.position.set(0, 0.78, 0.262); g.add(mouth);
  /* a soft glow under it */
  var halo = new T.Mesh(new T.CircleGeometry(0.55, 32), new T.MeshBasicMaterial({ color:0xbfd4ff, transparent:true, opacity:0, depthWrite:false, toneMapped:false, fog:false }));
  halo.rotation.x = -Math.PI / 2; halo.position.y = 0.005;
  g.traverse(function(o){ o.userData.dyn = true; o.renderOrder = 5; });
  g.visible = false; scene.add(g); scene.add(halo); halo.visible = false;
  GHOST.g = g; GHOST.body = mat; GHOST.eyes = eyeM; GHOST.halo = halo;
}
/* when it walks, as a function of the date and the time: one roll a minute through the night (about once every hour
   and a half), never again within 25 minutes of the last one. The same nights for every viewer */
var GHOST_V = 0.42, GHOST_STOP = 4.5;
function ghostLen(){ var L = 0; for (var i = 1; i < GHOST_PATH.length; i++) L += GHOST_PATH[i].distanceTo(GHOST_PATH[i - 1]); return L; }
function ghostRuns(){
  var dk = dayKey();
  if (GHOST.runsDay === dk) return GHOST.runs;
  var L = ghostLen(), runs = [], until = -1;
  for (var m = 0; m < 1440; m++) {
    var s = m * 60, h = s / 3600;
    if (s < until || !(h >= 22 || h < 5.5)) continue;
    var r = wrng("ghost", m);
    if (r() >= 0.011) continue;
    var pause = 0.35 + 0.3 * r(), dur = L / GHOST_V + GHOST_STOP;
    runs.push({ t0:s, dur:dur, pause:pause });
    until = s + dur + 1500;
  }
  GHOST.runsDay = dk; GHOST.runs = runs; GHOST.L = L;
  return runs;
}
/* the walk going on at world time t, or null (?ghost=1: one right away and then every 20 s, on this screen only) */
function ghostRunAt(t){
  if (GHOST.want) {
    var L = ghostLen(), dur = L / GHOST_V + GHOST_STOP;
    if (!GHOST.wantT0) GHOST.wantT0 = t + 4;
    var e = t - GHOST.wantT0;
    if (e < 0) return null;
    var k = Math.floor(e / (dur + 20)), t0 = GHOST.wantT0 + k * (dur + 20);
    return t - t0 < dur ? { t0:t0, dur:dur, pause:0.5 } : null;
  }
  var runs = ghostRuns();
  for (var i = 0; i < runs.length; i++) if (t >= runs[i].t0 && t < runs[i].t0 + runs[i].dur) return runs[i];
  return null;
}
function ghostTick(t, present){
  var night = darkTarget() > 0.8 && !present.length && (DAY.h >= 22 || DAY.h < 5.5);
  var run = (night || GHOST.want) ? ghostRunAt(t) : null;
  GHOST.on = !!run;
  if (!run) { if (GHOST.g) GHOST.g.visible = GHOST.halo.visible = false; return; }
  if (!GHOST.g) ghostBuild();
  var g = GHOST.g, P = GHOST_PATH, total = GHOST.L || ghostLen(), i;
  /* drifts slowly, stops partway down the aisle, turns to look at you, then moves on */
  var e = t - run.t0, dStop = run.pause * total, eStop = dStop / GHOST_V, d, stopped = 0;
  if (e < eStop) d = e * GHOST_V;
  else if (e < eStop + GHOST_STOP) { d = dStop; stopped = e - eStop; }
  else d = dStop + (e - eStop - GHOST_STOP) * GHOST_V;
  var u = Math.min(1, d / total), left = d, p = _ghP.copy(P[P.length - 1]), dir = _ghD.set(0, 0, 1);
  for (i = 1; i < P.length; i++) { var L = P[i].distanceTo(P[i - 1]); if (left <= L) { p.copy(P[i - 1]).lerp(P[i], left / L); dir.subVectors(P[i], P[i - 1]).normalize(); break; } left -= L; }
  g.visible = GHOST.halo.visible = true;
  var bob = 0.18 + 0.06 * Math.sin(t * 1.8);
  g.position.set(p.x + 0.04 * Math.sin(t * 1.1), bob, p.z);
  var yaw = Math.atan2(dir.x, dir.z);
  if (stopped > 0) { var look = Math.atan2(camera.position.x - g.position.x, camera.position.z - g.position.z); yaw = lerp(yaw, look, clamp(Math.min(stopped, GHOST_STOP - stopped) * 1.5, 0, 1)); }
  g.rotation.y = yaw; g.rotation.z = 0.06 * Math.sin(t * 1.3);
  var sc = 1 + 0.03 * Math.sin(t * 2.4); g.scale.set(sc, 1 / sc, sc);
  /* fades in and out; a little flicker */
  var a = clamp(Math.min(u, 1 - u) * 8, 0, 1) * (0.86 + 0.14 * Math.sin(t * 7.3) * Math.sin(t * 2.9));
  GHOST.body.opacity = 0.55 * a; GHOST.eyes.opacity = 0.9 * a; GHOST.halo.material.opacity = 0.16 * a;
  GHOST.halo.position.set(g.position.x, 0.005, g.position.z);
}
var _ghP = new V3(), _ghD = new V3();
var LIFE = { printers:[], counter:null, tray:null, box:null, can:null, sheet:null };
/* ---------- Debbie's cat: now and then it wanders in, says hi at her chair, naps on her desk, then leaves.
   A spotted golden tabby (bengal look): dark rosettes, banded tail with a black tip, white muzzle, green eyes.
   ?cat=1 calls it right away and again shortly after each visit */
var CAT = { g:null, on:false, next:0, want:/[?&]cat=1/.test(location.search || ""), segs:null, evs:[], lastSlot:-1, prank:"" };
window.__cat = CAT;
/* coat painted from Debbie's photos: warm brown with a gold sheen, dense black rosettes on the body,
   barred legs, stripes on the forehead and cheeks */
function catCanvas(w, h){ var c = document.createElement("canvas"); c.width = w; c.height = h; return { c:c, g:c.getContext("2d") }; }
function catTex(c){ var t = new T.CanvasTexture(c); t.colorSpace = T.SRGBColorSpace; t.anisotropy = 4; return t; }
function catFurTex(kind){
  var rs = seeded(kind === "body" ? 4242 : kind === "leg" ? 777 : 913), i;
  var K = catCanvas(256, 128), g = K.g;
  var gr = g.createLinearGradient(0, 0, 0, 128);
  gr.addColorStop(0, "#5e4428"); gr.addColorStop(0.35, "#8a6638"); gr.addColorStop(0.7, "#a9824c"); gr.addColorStop(1, "#cdb084");
  g.fillStyle = gr; g.fillRect(0, 0, 256, 128);
  /* fine ticking so it doesn't read as flat paint */
  for (i = 0; i < 900; i++) { g.fillStyle = rs() < 0.5 ? "rgba(40,28,15,0.18)" : "rgba(210,170,110,0.16)"; g.fillRect(rs() * 256, rs() * 128, 1.5, 3); }
  if (kind === "body") {
    for (i = 0; i < 58; i++) {
      var x = rs() * 256, y = 10 + rs() * 92, r = 5 + rs() * 7, ang = rs() * 3;
      g.fillStyle = "#1c130b"; g.beginPath(); g.ellipse(x, y, r * 1.5, r, ang, 0, Math.PI * 2); g.fill();
      if (r > 8) { g.fillStyle = "#6b4a28"; g.beginPath(); g.ellipse(x + 1, y, r * 0.7, r * 0.42, ang, 0, Math.PI * 2); g.fill(); }
    }
    /* spine line a little darker */
    g.fillStyle = "rgba(30,20,10,0.35)"; g.fillRect(0, 0, 256, 9);
  } else if (kind === "leg") {
    for (i = 0; i < 8; i++) { g.fillStyle = "#1c130b"; g.fillRect(0, 6 + i * 15 + rs() * 4, 256, 5 + rs() * 3); }
  } else {
    /* head: front of the sphere is at u = 0.25 (x = 64), top at the canvas top */
    g.fillStyle = "#1c130b";
    [-14, -7, 0, 7, 14].forEach(function(dx){ g.fillRect(64 + dx - 1.5, 6, 3, 30 - Math.abs(dx)); });
    [[38, 52], [90, 52], [34, 62], [94, 62]].forEach(function(q){ g.save(); g.translate(q[0], q[1]); g.rotate(q[0] < 64 ? 0.35 : -0.35); g.fillRect(-10, -1.5, 20, 3); g.restore(); });
    for (i = 0; i < 26; i++) { g.beginPath(); g.ellipse(128 + rs() * 128, 10 + rs() * 60, 4, 3, 0, 0, Math.PI * 2); g.fill(); }
    /* pale fur around the eyes and on the cheeks */
    g.fillStyle = "rgba(225,205,165,0.7)"; g.beginPath(); g.ellipse(64, 70, 26, 10, 0, 0, Math.PI * 2); g.fill();
  }
  return catTex(K.c);
}
function catBuild(){
  var fur = new T.MeshStandardMaterial({ map:catFurTex("body"), roughness:0.95 });
  var legFur = new T.MeshStandardMaterial({ map:catFurTex("leg"), roughness:0.95 }), headFur = new T.MeshStandardMaterial({ map:catFurTex("head"), roughness:0.95 });
  var dark = new T.MeshStandardMaterial({ color:0x1c130b, roughness:0.9 }), tan = new T.MeshStandardMaterial({ color:0x8f6a3c, roughness:0.95 });
  var white = new T.MeshStandardMaterial({ color:0xf1ece2, roughness:0.9 }), pink = new T.MeshStandardMaterial({ color:0xd88a86, roughness:0.6 });
  var eyeM = new T.MeshStandardMaterial({ color:0x8fae4a, roughness:0.2, emissive:0x1c2408 }), pupil = new T.MeshBasicMaterial({ color:0x080808 });
  var sph = new T.SphereGeometry(1, 18, 14), cyl = new T.CylinderGeometry(1, 1, 1, 10), cone = new T.ConeGeometry(1, 1, 10);
  function m(geo, mat, sx, sy, sz, x, y, z, par){ var o = new T.Mesh(geo, mat); o.scale.set(sx, sy, sz); o.position.set(x, y, z); o.castShadow = true; par.add(o); return o; }
  var root = new T.Group(), body = new T.Group(); root.add(body);
  m(sph, fur, 0.095, 0.09, 0.2, 0, 0.2, 0, body);
  m(sph, fur, 0.085, 0.085, 0.09, 0, 0.21, 0.12, body);
  m(sph, fur, 0.088, 0.088, 0.09, 0, 0.205, -0.12, body);
  m(sph, white, 0.06, 0.05, 0.07, 0, 0.16, 0.13, body);
  var head = new T.Group(); head.position.set(0, 0.29, 0.21); body.add(head);
  m(sph, headFur, 0.07, 0.064, 0.068, 0, 0, 0, head);
  m(sph, white, 0.04, 0.026, 0.03, 0, -0.026, 0.05, head);
  m(sph, tan, 0.03, 0.02, 0.022, 0, -0.012, 0.058, head);
  m(sph, pink, 0.01, 0.007, 0.007, 0, -0.004, 0.077, head);
  var eyes = [];
  [-1, 1].forEach(function(sd){
    var e = m(sph, eyeM, 0.014, 0.012, 0.008, sd * 0.028, 0.014, 0.058, head); eyes.push(e);
    m(sph, pupil, 0.5, 0.95, 0.6, 0, 0, 0.7, e);
    var ear = m(cone, tan, 0.03, 0.06, 0.02, sd * 0.042, 0.062, -0.005, head); ear.rotation.z = -sd * 0.3;
    var inner = m(cone, pink, 0.5, 0.7, 0.4, 0, -0.08, 0.5, ear);
    [0, 1].forEach(function(k){ var st = m(cyl, dark, 0.004, 0.06, 0.004, sd * (0.012 + k * 0.012), 0.045, 0.035, head); st.rotation.z = sd * 0.15; st.rotation.x = -0.5; });
  });
  var legs = [];
  [[-1, 0.13], [1, 0.13], [-1, -0.13], [1, -0.13]].forEach(function(q, i){
    var piv = new T.Group(); piv.position.set(q[0] * 0.05, 0.19, q[1]); body.add(piv);
    m(cyl, legFur, 0.022, 0.19, 0.022, 0, -0.095, 0, piv);
    m(sph, dark, 0.026, 0.016, 0.032, 0, -0.19, 0.01, piv);
    legs.push(piv);
  });
  var tail = [], par = body, n = 9;
  for (var i = 0; i < n; i++) {
    var sg = new T.Group(); sg.position.set(0, i ? 0 : 0.23, i ? -0.042 : -0.2); par.add(sg);
    var r = 0.019 - i * 0.0009, mat = i >= n - 2 ? dark : (i % 2 ? dark : tan);
    var c = m(cyl, mat, r, 0.046, r, 0, 0, -0.021, sg); c.rotation.x = Math.PI / 2;
    tail.push(sg); par = sg;
  }
  var shadow = new T.Mesh(new T.CircleGeometry(0.2, 20), new T.MeshBasicMaterial({ color:0x000000, transparent:true, opacity:0.18, depthWrite:false }));
  shadow.rotation.x = -Math.PI / 2; shadow.scale.set(0.7, 1.4, 1); shadow.position.y = 0.004; root.add(shadow);
  /* a bigger invisible target so the cat is easy to click */
  var hit = new T.Mesh(new T.SphereGeometry(0.32, 10, 8), new T.MeshBasicMaterial({ visible:false })); hit.position.y = 0.2; hit.userData.pet = "pixel"; root.add(hit); CAT.hit = hit;
  root.traverse(function(o){ o.userData.dyn = true; });
  root.visible = false; scene.add(root);
  CAT.g = root; CAT.body = body; CAT.head = head; CAT.legs = legs; CAT.tail = tail; CAT.eyes = eyes; CAT.shadow = shadow;
}
function catSpots(D){
  var o = D.deskOuter, floor = o.localToWorld(new V3(-0.55, 0, -0.1)); floor.y = 0;
  var top = D.deskGroup.localToWorld(new V3(-0.6, 0.7625, -0.8));
  var ahead = D.deskGroup.localToWorld(new V3(0.4, 0.7625, -0.55));
  return { floor:floor, top:top, face:Math.atan2(ahead.x - top.x, ahead.z - top.z) };
}
function catPose(t, mode, speed){
  var L = CAT.legs, T2 = CAT.tail, b = CAT.body, ph = CAT.gait || 0, i;
  if (mode === "walk") {
    var sw = 0.55;
    L[0].rotation.x = Math.sin(ph) * sw; L[3].rotation.x = Math.sin(ph) * sw;
    L[1].rotation.x = -Math.sin(ph) * sw; L[2].rotation.x = -Math.sin(ph) * sw;
    b.position.y = 0.008 * Math.abs(Math.sin(ph)); b.rotation.x = 0;
  } else if (mode === "lie") {
    L[0].rotation.x = L[1].rotation.x = -1.45; L[2].rotation.x = L[3].rotation.x = 1.35;
    b.position.y = -0.115; b.rotation.x = 0;
  } else if (mode === "jump") {
    L[0].rotation.x = L[1].rotation.x = -0.9 * speed; L[2].rotation.x = L[3].rotation.x = 0.9 * speed;
    b.position.y = 0; b.rotation.x = -0.35 * speed;
  } else {
    for (i = 0; i < 4; i++) L[i].rotation.x = 0;
    b.position.y = 0; b.rotation.x = 0;
  }
  /* tail: up with a curled tip when walking or saying hi, lying flat and curled around when napping */
  for (i = 0; i < T2.length; i++) {
    var s = T2[i];
    if (mode === "lie") { s.rotation.x = i ? 0 : -0.25; s.rotation.y = 0.32 + (i === T2.length - 1 ? 0.25 * Math.sin(t * 1.4) : 0); }
    else { s.rotation.x = i === 0 ? 1.05 : i < 5 ? 0.12 : -0.28; s.rotation.y = 0.12 * Math.sin(t * 2.1 + i * 0.5); }
  }
  /* slow blinks while napping */
  var blink = mode === "lie" ? (Math.sin(t * 0.5) > 0.2 ? 0.15 : 1) : ((t % 4.3) < 0.12 ? 0.15 : 1);
  CAT.eyes.forEach(function(e){ e.scale.y = 0.012 * blink; });
}
function catPathTo(path, d){ var hd = along(path, d); return { pos:tmpPos.clone(), yaw:hd }; }
/* ---------- Erica's two dogs (German shorthaired pointers, from her photo), lying on their beds past her desk.
   The big one: liver roan, brown flecked with white, olive collar. The small one: liver head and ears with a white
   blaze, white body with liver ticking, grey collar. They are in whenever Erica is in. */
var DOGS = { list:[], built:false };
window.__dogs = DOGS;
/* coats from the photos: Finn is dark chocolate liver, solid on the back and head, with fine white ticking that gets
   heavier on the chest, belly and legs (liver roan). Nina is white with small liver specks, a liver head and ears,
   a thin white blaze up the nose and a white muzzle. Body sphere: v = 0 is the back, v = 128 the belly */
function dogTex(kind, part){
  var K = catCanvas(256, 128), g = K.g, rs = seeded(kind === "big" ? 31 : 57) , i, x, y;
  var liver = "#33190f", white = "#f1ede6";
  if (part === "head") {
    g.fillStyle = liver; g.fillRect(0, 0, 256, 128);
    for (i = 0; i < 200; i++) { g.fillStyle = "rgba(90,50,34,0.35)"; g.fillRect(rs() * 256, rs() * 128, 2, 2); }
    if (kind === "small") {
      /* thin white blaze down the middle of the face (front of the sphere is u = 0.25) */
      g.fillStyle = white; g.beginPath(); g.moveTo(62, 20); g.lineTo(66, 20); g.lineTo(70, 128); g.lineTo(58, 128); g.closePath(); g.fill();
    } else {
      /* grey-white ticking on the muzzle and throat only */
      for (i = 0; i < 140; i++) { g.fillStyle = "rgba(205,198,188,0.5)"; g.fillRect(44 + rs() * 40, 80 + rs() * 48, 1.5, 1.5); }
    }
  } else if (part === "muzzle") {
    if (kind === "small") {
      g.fillStyle = white; g.fillRect(0, 0, 256, 128);
      g.fillStyle = liver; g.fillRect(0, 0, 256, 40); g.fillRect(100, 0, 156, 128); /* top and back of the muzzle stay liver */
      g.fillStyle = white; g.fillRect(56, 0, 16, 40);
      for (i = 0; i < 40; i++) { g.fillStyle = "rgba(51,25,15,0.7)"; g.beginPath(); g.arc(20 + rs() * 80, 50 + rs() * 70, 0.9, 0, 7); g.fill(); }
    } else {
      g.fillStyle = liver; g.fillRect(0, 0, 256, 128);
      for (i = 0; i < 220; i++) { g.fillStyle = "rgba(200,192,182,0.55)"; g.fillRect(rs() * 256, 40 + rs() * 88, 1.5, 1.5); }
    }
  } else {
    if (kind === "big") {
      g.fillStyle = liver; g.fillRect(0, 0, 256, 128);
      /* ticking: sparse on the back, dense lower down */
      for (i = 0; i < 2200; i++) {
        y = Math.pow(rs(), 0.55) * 128; x = rs() * 256;
        g.fillStyle = rs() < 0.75 ? "rgba(214,206,194," + (0.35 + 0.5 * y / 128) + ")" : "rgba(110,72,52,0.6)";
        g.fillRect(x, y, 1.3, 1.3);
      }
      /* a few solid liver patches where the ticking breaks */
      for (i = 0; i < 10; i++) { g.fillStyle = liver; g.beginPath(); g.ellipse(rs() * 256, 40 + rs() * 80, 6 + rs() * 8, 4 + rs() * 5, rs() * 3, 0, Math.PI * 2); g.fill(); }
    } else {
      g.fillStyle = white; g.fillRect(0, 0, 256, 128);
      /* small liver specks all over */
      for (i = 0; i < 300; i++) { g.fillStyle = "rgba(51,25,15," + (0.45 + rs() * 0.4) + ")"; g.beginPath(); g.arc(rs() * 256, rs() * 128, 0.6 + rs() * 1.0, 0, Math.PI * 2); g.fill(); }
      /* two small liver patches on the back */
      [[150, 14], [190, 24]].forEach(function(q){ g.fillStyle = liver; g.beginPath(); g.ellipse(q[0], q[1], 9, 6, 0.3, 0, Math.PI * 2); g.fill(); });
    }
  }
  return catTex(K.c);
}
function dogBuild(kind, at, yaw){
  var sc = kind === "big" ? 1 : 0.84;
  var coat = new T.MeshStandardMaterial({ map:dogTex(kind, "body"), roughness:0.85 }), headM = new T.MeshStandardMaterial({ map:dogTex(kind, "head"), roughness:0.8 });
  var liver = new T.MeshStandardMaterial({ color:0x33190f, roughness:0.8 }), nose = new T.MeshStandardMaterial({ color:0x3a201a, roughness:0.4 });
  var collar = new T.MeshStandardMaterial({ color:kind === "big" ? 0x5d6340 : 0x8d8f93, roughness:0.7 }), eyeM = new T.MeshStandardMaterial({ color:0x8a5a24, roughness:0.2 });
  var legM = kind === "big" ? coat : new T.MeshStandardMaterial({ map:dogTex("small", "body"), roughness:0.85 });
  var sph = new T.SphereGeometry(1, 18, 14), cyl = new T.CylinderGeometry(1, 1, 1, 10);
  function m(geo, mat, sx, sy, sz, x, y, z, par){ var o = new T.Mesh(geo, mat); o.scale.set(sx, sy, sz); o.position.set(x, y, z); o.castShadow = true; o.receiveShadow = true; par.add(o); return o; }
  var lying = [], standLegs = [], openEyes = [], shutEyes = [];
  var root = new T.Group(); root.position.copy(at); root.rotation.y = yaw; root.scale.setScalar(sc); scene.add(root);
  /* a round grey bed: stays by Erica's desk, the dog comes and goes */
  var bed = new T.Group(); bed.position.copy(at); bed.rotation.y = yaw; bed.scale.setScalar(sc); scene.add(bed);
  var bedM = new T.MeshStandardMaterial({ color:kind === "big" ? 0x7d8288 : 0x9aa0a6, roughness:0.95 });
  var rim = new T.Mesh(new T.TorusGeometry(0.33, 0.07, 10, 28), bedM); rim.rotation.x = -Math.PI / 2; rim.scale.set(1, 1.25, 1); rim.position.y = 0.06; rim.castShadow = rim.receiveShadow = true; bed.add(rim);
  m(cyl, bedM, 0.32, 0.05, 0.4, 0, 0.025, 0, bed);
  bed.traverse(function(o){ o.userData.dyn = true; });
  var body = new T.Group(); body.position.y = 0.04; root.add(body);
  /* lying like a sphinx: chest up, hips down, back legs tucked */
  m(sph, coat, 0.13, 0.115, 0.3, 0, 0.12, -0.02, body);
  m(sph, coat, 0.12, 0.13, 0.12, 0, 0.15, 0.17, body);
  [-1, 1].forEach(function(sd){
    lying.push(m(sph, coat, 0.06, 0.08, 0.13, sd * 0.11, 0.08, -0.17, body));
    var leg = m(cyl, legM, 0.028, 0.24, 0.028, sd * 0.065, 0.03, 0.3, body); leg.rotation.x = Math.PI / 2; lying.push(leg);
    lying.push(m(sph, legM, 0.033, 0.022, 0.045, sd * 0.065, 0.025, 0.42, body));
    /* standing legs, grown out when the dog gets up */
    [0.2, -0.2].forEach(function(z){
      var piv = new T.Group(); piv.position.set(sd * 0.07, 0.1, z); body.add(piv);
      m(cyl, legM, 0.026, 0.3, 0.026, 0, -0.15, 0, piv); m(sph, legM, 0.032, 0.02, 0.042, 0, -0.3, 0.012, piv);
      piv.scale.y = 0.001; piv.visible = false; standLegs.push(piv);
    });
  });
  var tail = m(cyl, coat, 0.02, 0.16, 0.02, 0.06, 0.08, -0.33, body); tail.rotation.set(1.3, 0, 0.5);
  var neck = m(sph, coat, 0.075, 0.08, 0.1, 0, 0.17, 0.27, body); neck.rotation.x = 0.9;
  var col = new T.Mesh(new T.TorusGeometry(0.07, 0.013, 8, 20), collar); col.position.set(0, 0.17, 0.3); col.rotation.x = Math.PI / 2 - 0.9; body.add(col);
  /* asleep: chin resting on the front paws */
  var head = new T.Group(); head.position.set(0, 0.105, 0.38); head.rotation.x = 0.12; body.add(head);
  m(sph, headM, 0.07, 0.075, 0.09, 0, 0, 0, head);
  var mz = m(sph, new T.MeshStandardMaterial({ map:dogTex(kind, "muzzle"), roughness:0.8 }), 0.045, 0.045, 0.085, 0, -0.028, 0.09, head);
  if (kind === "small") m(sph, new T.MeshStandardMaterial({ color:0xf1ede6, roughness:0.8 }), 0.04, 0.026, 0.066, 0, -0.05, 0.1, head);
  m(sph, nose, 0.025, 0.02, 0.018, 0, -0.012, 0.17, head);
  var ears = [];
  [-1, 1].forEach(function(sd){
    var ear = new T.Group(); ear.position.set(sd * 0.062, 0.03, -0.01); head.add(ear);
    m(sph, liver, 0.015, 0.075, 0.048, 0, -0.06, 0, ear); ear.rotation.z = sd * 0.15; ears.push(ear);
    shutEyes.push(m(sph, liver, 0.012, 0.0025, 0.008, sd * 0.038, 0.018, 0.077, head)); /* eyes closed */
    var oe = m(sph, eyeM, 0.012, 0.012, 0.008, sd * 0.038, 0.018, 0.076, head); oe.visible = false; openEyes.push(oe);
  });
  var shadow = new T.Mesh(new T.CircleGeometry(0.42, 24), new T.MeshBasicMaterial({ color:0x000000, transparent:true, opacity:0.14, depthWrite:false }));
  shadow.rotation.x = -Math.PI / 2; shadow.scale.set(0.95, 1.25, 1); shadow.position.y = 0.003; root.add(shadow);
  root.traverse(function(o){ o.userData.dyn = true; });
  /* a bigger invisible target so the dog is easy to click: opens its ID card */
  var hit = new T.Mesh(new T.SphereGeometry(0.34, 10, 8), new T.MeshBasicMaterial({ visible:false })); hit.position.y = 0.22; root.add(hit);
  return { hit:hit, kind:kind, bedAt:at.clone(), baseYaw:yaw, lookYaw:yaw, root:root, bed:bed, mode:"bed", hw:0, body:body, head:head, ears:ears, tail:tail, neck:neck, col:col, lying:lying, standLegs:standLegs, openEyes:openEyes, shutEyes:shutEyes, w:0 };
}
function dogPose(d, w){
  d.body.position.y = 0.04 + 0.205 * w;
  d.lying.forEach(function(o){ o.visible = w < 0.35; });
  d.standLegs.forEach(function(l){ l.visible = w > 0.02; l.scale.y = Math.max(0.001, w); });
  d.neck.position.set(0, lerp(0.17, 0.28, w), lerp(0.27, 0.25, w)); d.neck.rotation.x = lerp(0.9, 0.35, w);
  d.col.position.set(0, lerp(0.17, 0.29, w), lerp(0.3, 0.27, w)); d.col.rotation.x = Math.PI / 2 - lerp(0.9, 0.35, w);
  d.head.position.set(0, lerp(0.105, 0.39, w), lerp(0.38, 0.31, w)); d.head.rotation.x = lerp(0.12, -0.05, w);
  d.openEyes.forEach(function(e){ e.visible = w > 0.4; }); d.shutEyes.forEach(function(e){ e.visible = w <= 0.4; });
}
/* the dogs go wherever Erica goes: they walk out with her (home, lunch, meetings) and walk back in with her.
   At her desk they sleep on their beds; now and then Erica comes over to pet them, and now and then one gets up,
   stretches, turns around on the bed and lies back down. ?dogs=1 makes the petting and stretching come quickly */
var DOGS_FAST = /[?&]dogs=1/.test(location.search || "");
/* the dogs only leave with Erica at the end of the day; meetings, lunch and errands they sleep through on their beds */
var DOG_LEAVE = { home:1 };
function dogWalkPose(d, t, moving){
  dogPose(d, 1); d.body.rotation.x = 0; d.tail.rotation.x = 1.3;
  var ph = (d.gait || 0), L = d.standLegs, sw = moving ? 0.5 : 0;
  L[0].rotation.x = Math.sin(ph) * sw; L[3].rotation.x = Math.sin(ph) * sw;
  L[1].rotation.x = -Math.sin(ph) * sw; L[2].rotation.x = -Math.sin(ph) * sw;
  d.body.position.y += moving ? 0.01 * Math.abs(Math.sin(ph)) : 0;
  d.tail.rotation.z = 0.5 + (moving ? 0.35 * Math.sin(t * 9) : 0);
}
function dogMoveTo(d, target, dt, vmax){
  var dx = target.x - d.root.position.x, dz = target.z - d.root.position.z, dist = Math.hypot(dx, dz);
  if (dist < 0.02) return 0;
  var v = Math.min(vmax, dist * 2.4), step = Math.min(dist, v * dt);
  d.root.position.x += dx / dist * step; d.root.position.z += dz / dist * step;
  var hd = Math.atan2(dx, dz), dy = Math.atan2(Math.sin(hd - d.root.rotation.y), Math.cos(hd - d.root.rotation.y));
  d.root.rotation.y += dy * (1 - Math.exp(-dt * 8));
  d.gait = (d.gait || 0) + dt * v / 0.18 * Math.PI;
  return dist;
}
/* world side of the dogs (reset with the world): Erica's walk in or out that they follow, and their stretches */
var DOGW = { walk:null, list:[{ st:0, stretchAt:0 }, { st:0, stretchAt:0 }] };
var DOG_BEDS = [{ at:new V3(1.55, 0, -2.45), yaw:-Math.PI / 2 - 0.25 }, { at:new V3(1.75, 0, -3.2), yaw:-Math.PI / 2 + 0.2 }];
/* how far behind Erica each dog walks (seconds), and how fast they trot from her desk to their beds */
var DOG_LAG = [0.8, 1.35], DOG_TROT = 0.9;
/* where a dog is at world time t: { mode:"gone"|"bed"|"walk", pos, yaw } (pure: the world state and the clock) */
var _dgA = new V3(), _dgB = new V3();
function dogAt(i, t, out){
  var E = BY.erica, W = DOGW.walk, bed = DOG_BEDS[i], lag = DOG_LAG[i], side = i ? 0.28 : -0.22;
  out = out || { pos:new V3(), yaw:0, mode:"gone" };
  out.mode = "bed"; out.pos.copy(bed.at); out.yaw = bed.yaw;
  if (!E) { out.mode = "gone"; return out; }
  function trail(tt){
    along(W.path, walkD(W.w, tt - W.ts)); _dgA.copy(tmpPos);
    var hd = along(W.path, walkD(W.w, tt - W.ts + 0.05));
    _dgA.x += side * Math.cos(hd); _dgA.z -= side * Math.sin(hd);
    return hd;
  }
  if (W && !W.back) {
    /* leaving with Erica at the end of the day: up from the bed, then right behind her and out */
    if (t < W.ts) return out;
    var p0 = W.path.pts[0], hd = trail(t - lag), k = ease((t - W.ts) / Math.max(1.4, Math.hypot(p0.x - bed.at.x, p0.z - bed.at.z) / 0.9));
    out.pos.lerpVectors(bed.at, _dgA, k); out.yaw = hd; out.mode = "walk";
    if (t - lag > W.ts + W.w.D + 0.5 || Math.abs(out.pos.x) > 4.4) out.mode = "gone";
    return out;
  }
  if (W && W.back) {
    /* arriving with her in the morning: in right behind her, then over to their beds */
    if (t - lag < W.ts) { out.mode = "gone"; return out; }
    var te = W.ts + W.w.D + lag;
    if (t < te) { out.yaw = trail(t - lag); out.pos.copy(_dgA); out.mode = Math.abs(_dgA.x) > 4.4 ? "gone" : "walk"; return out; }
    trail(te - lag); _dgB.copy(_dgA);
    var L = Math.hypot(bed.at.x - _dgB.x, bed.at.z - _dgB.z), d = (t - te) * DOG_TROT;
    if (d < L) { out.pos.lerpVectors(_dgB, bed.at, d / L); out.yaw = Math.atan2(bed.at.x - _dgB.x, bed.at.z - _dgB.z); out.mode = "walk"; }
    return out;
  }
  /* no walk today yet: they are in only if Erica is */
  if (homeNow(E) && (E.state === "away" || !visAt(E, t))) out.mode = "gone";
  return out;
}
var _dogTmp = { pos:new V3(), yaw:0, mode:"" };
/* director: Erica pets the dogs once in a while (they are on their beds whenever she is at her desk), the walk they
   follow her on, and when each one gets up for a stretch */
function dogsWalkWatch(){
  var E = BY.erica, tr = E && E.trip;
  if (tr && tr.kind === "home" && tr.w && (E.state === "walk" || E.state === "up") && (!DOGW.walk || DOGW.walk.src !== tr || DOGW.walk.back !== !!tr.back || DOGW.walk.ts !== tr.ts))
    DOGW.walk = { src:tr, path:tr.path, w:tr.w, ts:tr.ts, back:!!tr.back };
}
function simDogs(t){
  var E = BY.erica;
  if (!E) return;
  if (!DOGS.petAt) DOGS.petAt = t + (DOGS_FAST ? 25 : rand(700, 1400));
  if (t > DOGS.petAt && !DOGS.pet) {
    /* busy right now: she tries again a little later */
    if (!idleAtDesk(E)) DOGS.petAt = t + 20;
    else { DOGS.petAt = t + (DOGS_FAST ? 60 : rand(1500, 2700));
    goSpot(E, t, new V3(1.05, 0, -2.8), new V3(1.65, 0.2, -2.8), 7, "Saying hi to the dogs", "fixprinter", function(q, t2){
      DOGS.pet = t2; sayLater(E, choose(["Hi Finn! Hi Nina!", "Who's a good dog? Finn is!", "Nina, sweetie, are you comfy?", "Hello my loves!", "Are you two comfy?"]), t2 + 0.4, 2.6);
    }, function(){ DOGS.pet = 0; }); }
  }
  DOGW.list.forEach(function(d, i){
    if (!d.stretchAt) d.stretchAt = t + (DOGS_FAST ? 12 + i * 20 : rand(600, 1500));
    if (d.st && t - d.st > 6.2) { d.st = 0; d.stretchAt = t + (DOGS_FAST ? 40 : rand(900, 1800)); }
    if (!d.st && t >= d.stretchAt) {
      /* only on the bed, with Erica around and nobody bothering them; otherwise try again in a minute */
      if (dogAt(i, t, _dogTmp).mode === "bed" && !catNearDogs(t) && !DOGS.pet && E.state !== "away") d.st = t;
      else d.stretchAt = t + 60;
    }
  });
}
/* the next world second the dogs need the director */
function dogsDue(t){
  var n = Infinity, E = BY.erica;
  if (!E) return n;
  if (DOGS.petAt) n = Math.min(n, DOGS.petAt + 1); else n = t + 1;
  for (var i = 0; i < DOGW.list.length; i++) { var d = DOGW.list[i]; n = Math.min(n, !d.stretchAt ? t + 1 : d.st ? d.st + 7.2 : d.stretchAt); }
  return n;
}
/* Pixel close to the dog beds (they look up at it) */
var _catN = new V3();
function catNearDogs(t){ return !!catPosAt(t, _catN) && Math.abs(_catN.x) < 2.9 && _catN.z < 6.2; }
/* drawing: the dogs from dogAt, the stretch times and the petting */
function dogsTick(t, dt){
  var E = BY.erica;
  if (!E) return;
  if (!DOGS.built) {
    DOGS.built = true;
    DOGS.list.push(dogBuild("big", DOG_BEDS[0].at, DOG_BEDS[0].yaw));
    DOGS.list.push(dogBuild("small", DOG_BEDS[1].at, DOG_BEDS[1].yaw));
  }
  var catNear = catPosAt(t, _catN) && Math.abs(_catN.x) < 2.9 && _catN.z < 6.2;
  DOGS.list.forEach(function(d, i){
    var S = dogAt(i, t, d.at || (d.at = { pos:new V3(), yaw:0, mode:"" }));
    d.mode = S.mode;
    if (S.mode === "gone") { d.root.visible = false; d.w = 0; d.hw = 0; return; }
    d.root.visible = true;
    d.root.position.copy(S.pos);
    if (S.mode === "walk") {
      d.root.rotation.y = S.yaw;
      d.gait = t * 9.4;
      dogWalkPose(d, t, true); d.w = 1; d.hw = 0;
      return;
    }
    /* on the bed */
    var ws = DOGW.list[i], e = ws.st ? t - ws.st : -1, want = catNear ? 1 : 0, bow = 0;
    if (e >= 0 && e < 6.2 && !catNear) {
      if (e < 4.6) want = 1;
      if (e > 0.9 && e < 2.6) bow = Math.sin(Math.PI * (e - 0.9) / 1.7);
    } else e = -1;
    var yawT = catNear ? Math.atan2(_catN.x - S.pos.x, _catN.z - S.pos.z) : S.yaw;
    if (e > 2.6 && e < 4.4) d.root.rotation.y = S.yaw + Math.PI * 2 * ease((e - 2.6) / 1.8);
    else { var dy = Math.atan2(Math.sin(yawT - d.root.rotation.y), Math.cos(yawT - d.root.rotation.y)); d.root.rotation.y += dy * (1 - Math.exp(-dt * (d.w > 0.5 ? 4 : 2))); }
    d.w = want > d.w ? Math.min(1, d.w + dt / (0.7 + i * 0.25)) : Math.max(0, d.w - dt / 1.4);
    dogPose(d, ease(d.w));
    d.standLegs.forEach(function(l){ l.rotation.x = 0; });
    d.body.rotation.x = 0.32 * bow;
    if (bow > 0) { d.standLegs[0].rotation.x = d.standLegs[2].rotation.x = -0.7 * bow; d.tail.rotation.z = 0.5; d.tail.rotation.x = 1.3 - 0.8 * bow; } else d.tail.rotation.x = 1.3;
    if (e > 2.6 && e < 4.4) { var ph2 = (e - 2.6) * 9; d.standLegs[0].rotation.x = 0.35 * Math.sin(ph2); d.standLegs[3].rotation.x = 0.35 * Math.sin(ph2); d.standLegs[1].rotation.x = -0.35 * Math.sin(ph2); d.standLegs[2].rotation.x = -0.35 * Math.sin(ph2); }
    /* being petted: heads up, eyes open, tails going */
    var petting = DOGS.pet && t - DOGS.pet < 7 && d.w < 0.1;
    d.hw += ((petting ? 1 : 0) - d.hw) * (1 - Math.exp(-dt * 4));
    if (d.hw > 0.01 && d.w < 0.1) {
      d.head.position.y = lerp(0.105, 0.24, d.hw); d.head.rotation.x = lerp(0.12, -0.15, d.hw);
      d.neck.position.y = lerp(0.17, 0.22, d.hw);
      d.openEyes.forEach(function(e2){ e2.visible = d.hw > 0.4; }); d.shutEyes.forEach(function(e2){ e2.visible = d.hw <= 0.4; });
      d.tail.rotation.z = 0.5 + 0.5 * d.hw * Math.sin(t * 14);
    }
  });
}
/* ---------- the cat's mischief: on some visits it knocks a cup off someone's desk on the way in, swats the
   pumpkin trophy off the shelf before leaving, or jumps into the big tree. Whatever falls is back in place a few
   seconds later. ?catprank=cup, trophy or tree forces one (with ?cat=1) */
var PRANK_FORCE = (/[?&]catprank=(cup|trophy|tree)/.exec(location.search || "") || [])[1] || "";
/* what the cat knocked over, as world state: { q, t0, fix } (q only for a cup) */
var CATW = { cup:null, trophy:null, tree:null };
/* a coffee dropped on the way back from the kitchen: { q, at, fix, pos }. One or two a day at most, someone nearby
   comes to help clean it up. Planned by the director like everything else, so everyone sees the same mess. */
var DROPW = { cur:null, day:0, n:0 };
function dropCoffee(p, t){
  var dk = dayKey();
  if (DROPW.day !== dk) { DROPW.day = dk; DROPW.n = 0; }
  if (DROPW.n >= 2 || (DROPW.cur && t < DROPW.cur.fix + 1) || p.guest || p.remote || R() > 0.22) return false;
  DROPW.n++;
  /* it lands in the aisle beside their desk, a bit ahead of where they stop */
  var pos = new V3(p.seat.x * 0.32, 0, p.seat.z + (R() - 0.5) * 0.8);
  var rec = { q:p, at:t, fix:t + 600, pos:pos, rot:R() * Math.PI * 2, color:cupColor(p) };
  DROPW.cur = rec;
  sayLater(p, choose(["Oops!! My coffee...", "Nooo, my coffee!", "Oh no. That was a full cup lol", "Great. Just great. My coffee."]), t + 0.2, 2.8);
  var helpers = PEOPLE.filter(function(q){ return q !== p && !q.guest && !q.remote && q.state === "sit" && !q.chatWith && !q.trip && visAt(q, t); })
    .sort(function(a, b){ return Math.hypot(a.seat.x - pos.x, a.seat.z - pos.z) - Math.hypot(b.seat.x - pos.x, b.seat.z - pos.z) || a.idx - b.idx; });
  var h = helpers[0];
  if (!h) { rec.fix = t + 14; return true; }
  /* the helper stands in the middle of the aisle, beside the mess, not on top of it */
  var spot = new V3(pos.x * 0.15, 0, pos.z + (pos.z > h.seat.z ? -0.3 : 0.3));
  goSpot(h, t, spot, pos.clone(), 9, "Helping clean up a spilled coffee", "fixprinter", function(q2, t2){
    rec.fix = t2 + 6.5;
    sayLater(q2, choose(["Here, I've got paper towels.", "Don't worry, happens to everyone.", "All good, I'll grab it.", "No harm done. Want me to make you another?"]), t2 + 0.3, 2.8);
    sayLater(p, choose(["Thank you!! You're the best.", "Thanks, I owe you one.", "Ugh, thank you."]), t2 + 3.2, 2.4);
  });
  return true;
}
function catFloorOf(q){ q.deskOuter.updateWorldMatrix(true, false); var f = q.deskOuter.localToWorld(new V3(-0.55, 0, -0.1)); f.y = 0; return f; }
function catTopOf(q, out){ q.deskGroup.updateWorldMatrix(true, false); return q.deskGroup.localToWorld((out || new V3()).set(-0.42, 0.7625, -0.72)); }
var CAT_UNDER = new V3(-2.18, 0.7625, 0.52), CAT_TREE_TOP = new V3(1.0, 0.75, 5.78), CAT_TREE_LAND = new V3(0.55, 0, 5.6);
/* Debbie can have the cat over: at her desk, not busy */
function catAtDesk(D, t){ return D && D.state === "sit" && visAt(D, t) && !D.chatWith && !teamCallNow() && !lunchNow(D) && !DAY.closed; }
/* the director plans a visit as timed segments (walk, hi, up, nap, ...) and timed events (lines, knocks); the
   drawing poses the cat from the segments and the clock */
function catSeg(S, ph, dur, o){ var s = o || {}; s.ph = ph; s.t0 = S.at; s.t1 = S.at + dur; S.list.push(s); S.at = s.t1; return s; }
function catWalk(S, path, v, o){ o = o || {}; o.path = path; o.v = v; return catSeg(S, "walk", path.L / v, o); }
function catEv(at, k, o){ var e = o || {}; e.at = at; e.k = k; CAT.evs.push(e); CAT.evs.sort(function(a, b){ return a.at - b.at; }); }
function catPlan(t, D, prank, victim, nap){
  var S = { list:[], at:t }, debF = catFloorOf(D), w;
  if (prank === "tree") {
    w = catWalk(S, makePath([EXIT_SPOT.clone(), new V3(2.2, 0, 6.6), new V3(0.75, 0, 6.2), new V3(0.62, 0, 5.85)]), 0.62);
    catEv(w.t0 + (w.t1 - w.t0) * 0.55, "seen");
    var tj = catSeg(S, "tjump", 0.9, { from:w.path.pts[w.path.pts.length - 1].clone() });
    catEv(tj.t0 + 0.41, "tree");
    catWalk(S, makePath([CAT_TREE_LAND.clone(), new V3(0.5, 0, 6.6), new V3(2.2, 0, 7.0), EXIT_SPOT.clone()]), 1.9);
    return S.list;
  }
  if (victim) {
    var vF = catFloorOf(victim);
    w = catWalk(S, aislePath(EXIT_SPOT.clone(), 0, vF, victim.side), 0.62);
    catEv(w.t0 + (w.t1 - w.t0) * 0.55, "seen");
    catSeg(S, "pup", 0.7, { q:victim, from:vF });
    var sw = catSeg(S, "swat", 1.9, { q:victim });
    catEv(sw.t0 + 0.9, "swat", { q:victim });
    catSeg(S, "pdown", 0.7, { q:victim, to:vF });
    catWalk(S, aislePath(vF, victim.side, debF, D.side), 0.9);
  } else {
    w = catWalk(S, aislePath(EXIT_SPOT.clone(), 0, debF, D.side), 0.62);
    catEv(w.t0 + (w.t1 - w.t0) * 0.55, "seen");
  }
  var hi = catSeg(S, "hi", 5, { at:debF });
  catEv(hi.t0 + 0.4, "hi");
  catSeg(S, "up", 0.75, { from:debF });
  var np = catSeg(S, "nap", nap);
  catEv(np.t0 + 4, "nap");
  catPlanOut(S, prank, D);
  return S.list;
}
/* after the nap: the trophy run, or down and out */
function catPlanOut(S, prank, D){
  var fl = catFloorOf(D);
  if (prank === "trophy" && !(CATW.trophy && S.at < CATW.trophy.fix + 1)) {
    catSeg(S, "toshelf", 1.4);
    var lp = catSeg(S, "leap", 1.0);
    catEv(lp.t0 + 0.45, "trophy");
    catSeg(S, "down", 0.75, { from:CAT_UNDER });
    catWalk(S, aislePath(fl, D.side, EXIT_SPOT.clone(), 0), 1.35);
  } else {
    var dn = catSeg(S, "down", 0.75);
    catEv(dn.t0, "bye");
    catWalk(S, aislePath(fl, D.side, EXIT_SPOT.clone(), 0), 0.62);
  }
}
/* director: Debbie goes and puts back whatever Pixel knocked over (it stays down until she gets there).
   If she cannot go (busy, away), it is back on its own a few seconds later. */
var DEB_FIX = {
  cup:{ label:"Fixing the cup Pixel knocked over", line:["There you go, all cleaned up. Sorry again!", "Fixed! Pixel owes you a coffee lol", "All good, sorry about that!"] },
  trophy:{ label:"Putting the trophy back", line:["Back where it belongs.", "Our trophy is safe, don't worry.", "Okay, trophy is back up!"] },
  tree:{ label:"Standing the tree back up", line:["There, the tree is up again.", "Tree saved!", "Okay, back up. Pixel!!"] }
};
function debbieFix(kind, T){
  var D = BY.debbie, rec = CATW[kind];
  if (!rec) return;
  if (!D || D.state !== "sit" || D.chatWith || D.trip || !visAt(D, T)) { rec.fix = T + 8; return; }
  var spot, face;
  if (kind === "cup") { var q = rec.q; spot = new V3(q.seat.x * 0.62, 0, q.seat.z - 0.5); face = catTopOf(q); }
  else if (kind === "trophy") { spot = new V3(-1.2, 0, 0.42); face = new V3(-2.18, 0.4, 0.52); }
  else { spot = new V3(0.5, 0, 5.45); face = CAT_TREE_TOP.clone(); }
  var F = DEB_FIX[kind];
  goSpot(D, T, spot, face, 5.5, F.label, "fixprinter", function(q2, t2){
    rec.fix = t2 + 2.2;
    sayLater(q2, choose(F.line), t2 + 2.6, 2.6);
  });
  rec.fix = T + 90;
}
/* director: the events of a visit, at their times */
function catFire(e, T){
  var D = BY.debbie, at = e.at, nb, wit;
  if (e.k === "seen") {
    nb = neighbours(D).filter(function(q){ return q.state === "sit" && visAt(q, T); });
    if (nb.length && R() < 0.7) sayLater(choose(nb), choose(["Wait, is that Pixel?!", "Debbie, Pixel is here lol", "We have a visitor!", "Omg Pixel!!"]), at, 2.8);
  } else if (e.k === "hi") sayLater(D, choose(["Hi Pixel! What are you doing here?", "Pixel! Hi baby!", "Look who came to visit!", "Hello sweetie!", "Hi my love! Came to check on me?"]), at, 3);
  else if (e.k === "nap") sayLater(D, choose(["Okay Pixel, you can stay a bit.", "That's my desk, you know.", "So comfy, huh?", "Don't sit on my keyboard!"]), at, 3);
  else if (e.k === "bye") { if (catAtDesk(D, T)) sayLater(D, choose(["Bye Pixel!", "Off you go!", "See you later, baby."]), at + 0.3, 2.4); }
  else if (e.k === "swat") {
    var V = e.q;
    /* the cup stays on the floor until the visit is over, then Debbie comes to pick it up */
    CATW.cup = { q:V, t0:at, fix:at + 600, pending:true };
    sayLater(V, choose(["HEY!! My cup!", "Nooo, really?!", "Debbie!! Pixel!!", "Did Pixel just..."]), at + 0.5, 2.8);
    sayLater(D, choose(["Pixel!! I'm so sorry!!", "Oh no, I'm so sorry!! Bad kitty!", "Sorry sorry sorry! I'll get you a new one lol"]), at + 3.3, 3);
  } else if (e.k === "tree") {
    CATW.tree = { t0:at, fix:at + 600 };
    debbieFix("tree", T);
    var near = PEOPLE.filter(function(q){ return q.state === "sit" && visAt(q, T) && !q.remote && !q.guest; }).sort(function(x, y){ return Math.abs(x.z - 5.75) - Math.abs(y.z - 5.75) || x.idx - y.idx; });
    if (near[0]) sayLater(near[0], choose(["THE TREE!!", "Nooo, the tree!!", "Did Pixel just knock the tree over?!"]), at + 0.5, 2.6);
    if (visAt(D, T) && D !== near[0]) sayLater(D, choose(["PIXEL!! Nooo!", "Pixel, what did you do?!", "Pixel!! Come back here!"]), at + 2.6, 2.8);
  } else if (e.k === "trophy") {
    CATW.trophy = { t0:at, fix:at + 600 };
    debbieFix("trophy", T);
    sayLater(D, choose(["NOOO, the trophy!!", "Not the trophy!!", "Our first place!! Noo!"]), at + 0.4, 2.8);
    wit = PEOPLE.filter(function(q){ return q !== D && q.state === "sit" && visAt(q, T) && !q.remote && !q.guest; });
    if (wit.length) sayLater(choose(wit), choose(["Did Pixel just take down the trophy?! lol", "Hahaha Pixel has no respect", "The trophy!! Is it okay?"]), at + 3.4, 3);
  }
}
/* director: when Pixel comes over. The clock decides, so it is the same visit for everyone: one visit every
   45 minutes (CAT_EVERY), 2 to 5 minutes into each 45 minute slot, if Debbie is at work (not at lunch or on the call) */
var CAT_EVERY = 45 * 60;
function catSlotAt(slot){ var sr = wrng("cat45", slot); return { at:slot * CAT_EVERY + 120 + sr() * 180, sr:sr }; }
function simCat(t){
  var D = BY.debbie;
  if (!D || !D.deskOuter) return;
  while (CAT.evs.length && CAT.evs[0].at <= t) catFire(CAT.evs.shift(), t);
  if (CAT.on) {
    var L = CAT.segs, last = L[L.length - 1], np = null;
    for (var i = 0; i < L.length; i++) if (L[i].ph === "nap" && L[i].t0 <= t && t < L[i].t1) np = L[i];
    /* the nap lasts its 10 minutes on Debbie's desk even if she gets up for a bit; only her going home ends it early */
    if (np && t - np.t0 > 3 && homeNow(D)) {
      L.length = L.indexOf(np) + 1; np.t1 = t;
      CAT.evs = CAT.evs.filter(function(e){ return e.at <= t; });
      var S = { list:L, at:t }; catPlanOut(S, CAT.prank, D);
      last = L[L.length - 1];
    }
    if (t >= last.t1) { CAT.on = false; if (CAT.want) CAT.next = t + 30; }
    if (!CAT.on && CATW.cup && CATW.cup.pending) { CATW.cup.pending = false; debbieFix("cup", t); }
    return;
  }
  var sr, hr = Math.floor(DAY.h);
  if (CAT.want) {
    if (!CAT.next) CAT.next = t + 5;
    if (t < CAT.next) return;
    CAT.next = t + 5;
    if (!catAtDesk(D, t)) return;
    sr = wrng("catwant", t);
  } else {
    var slot = Math.floor(t / CAT_EVERY);
    if (CAT.lastSlot === slot) return;
    var cs = catSlotAt(slot); sr = cs.sr;
    if (t < cs.at || t > cs.at + 120) return;
    if (!(visAt(D, t) && !lunchNow(D) && !teamCallNow() && !DAY.closed)) return;
    CAT.lastSlot = slot;
  }
  var r = sr(), prank = PRANK_FORCE || (r < 0.15 ? "cup" : r < 0.3 ? "trophy" : r < 0.45 ? "tree" : ""), victim = null;
  if (prank === "tree" && (!seasonFx.tree2 || (CATW.tree && t < CATW.tree.fix + 2))) prank = "";
  if (prank === "cup") {
    var vs = PEOPLE.filter(function(q){ return q !== D && !q.remote && !q.guest && q.cup && q.deskOuter && q.state === "sit" && visAt(q, t) && !(CATW.cup && CATW.cup.q === q && t < CATW.cup.fix) && !(MISHAP.cur && MISHAP.cur.cup === q.cup); });
    if (vs.length) victim = vs[Math.floor(sr() * vs.length)]; else prank = "";
  }
  CAT.prank = prank; CAT.on = true;
  CAT.segs = catPlan(t, D, prank, victim, CAT.want ? 25 : 600); /* 10 minutes with Debbie (less if she gets up) */
}
/* the next world second the cat needs the director */
function catDue(t){
  if (CAT.on) {
    var n = CAT.segs[CAT.segs.length - 1].t1;
    if (CAT.evs.length) n = Math.min(n, CAT.evs[0].at);
    for (var i = 0; i < CAT.segs.length; i++) { var s = CAT.segs[i]; if (s.ph === "nap" && t < s.t1) n = Math.min(n, Math.max(s.t0 + 3, t + 1)); }
    return n;
  }
  if (CAT.want) return CAT.next || t + 1;
  var slot = Math.floor(t / CAT_EVERY), dk = dayKey();
  if (CAT.lastSlot !== slot) {
    if (CAT.slotKey !== dk * 1000 + slot) { CAT.slotKey = dk * 1000 + slot; CAT.slotAt = catSlotAt(slot).at; }
    if (t <= CAT.slotAt + 120) return t < CAT.slotAt ? CAT.slotAt : t + 1;
  }
  return (slot + 1) * CAT_EVERY + 120;
}
/* the segment of the visit at world time t (null: no cat) */
function catSegAt(t){
  var L = CAT.segs;
  if (!L || !L.length || t < L[0].t0 || t >= L[L.length - 1].t1) return null;
  for (var i = 0; i < L.length; i++) if (t < L[i].t1) return L[i];
  return null;
}
function angLerp(a, b, k){ return a + Math.atan2(Math.sin(b - a), Math.cos(b - a)) * k; }
/* where the cat is at world time t and which way it faces (pure): returns the segment, or null */
var _ctA = new V3(), _ctB = new V3();
function catPosAt(t, out){
  var s = catSegAt(t), D = BY.debbie;
  if (!s) return null;
  var sp = catSpots(D), u, a, b, k;
  s.yaw = 0; s.lift = 0;
  if (s.ph === "walk") { s.d = clamp(s.v * (t - s.t0), 0, s.path.L); s.yaw = along(s.path, s.d); out.copy(tmpPos); }
  else if (s.ph === "hi") {
    out.copy(s.at);
    var look = Math.atan2(D.seat.x - out.x, D.seat.z - out.z), pw = CAT.segs[CAT.segs.indexOf(s) - 1];
    var y0 = pw && pw.path ? along(pw.path, pw.path.L) : look;
    s.yaw = angLerp(y0, look + 0.9 * Math.sin((t - s.t0) * 1.2), ease((t - s.t0) / 0.8));
  } else if (s.ph === "up" || s.ph === "down" || s.ph === "pup" || s.ph === "pdown") {
    u = clamp((t - s.t0) / (s.t1 - s.t0), 0, 1); k = ease(u);
    if (s.ph === "up") { a = _ctA.copy(s.from); b = _ctB.copy(sp.top); }
    else if (s.ph === "down") { a = _ctA.copy(s.from || sp.top); b = _ctB.copy(sp.floor); }
    else if (s.ph === "pup") { a = _ctA.copy(s.from); b = catTopOf(s.q, _ctB); }
    else { a = catTopOf(s.q, _ctA); b = _ctB.copy(s.to); }
    out.lerpVectors(a, b, k); out.y += (s.ph === "pup" ? 0.3 : 0.32) * Math.sin(Math.PI * u);
    s.yaw = Math.atan2(b.x - a.x, b.z - a.z); s.lift = Math.sin(Math.PI * u);
  } else if (s.ph === "swat") {
    catTopOf(s.q, out);
    s.q.cup.getWorldPosition(_ctA);
    s.yaw = Math.atan2(_ctA.x - out.x, _ctA.z - out.z);
  } else if (s.ph === "tjump") {
    u = clamp((t - s.t0) / 0.9, 0, 1);
    if (u < 0.5) { out.lerpVectors(s.from, CAT_TREE_TOP, ease(u * 2)); out.y += 0.25 * Math.sin(Math.PI * u * 2); }
    else out.lerpVectors(CAT_TREE_TOP, CAT_TREE_LAND, ease((u - 0.5) * 2));
    s.yaw = Math.atan2(1.25 - s.from.x, 5.75 - s.from.z); s.lift = Math.sin(Math.PI * u);
  } else if (s.ph === "nap") {
    out.copy(sp.top);
    s.yaw = angLerp(Math.atan2(sp.top.x - sp.floor.x, sp.top.z - sp.floor.z), sp.face, ease((t - s.t0) / 1.5));
  } else if (s.ph === "toshelf") {
    u = clamp((t - s.t0) / 1.4, 0, 1);
    out.lerpVectors(sp.top, CAT_UNDER, ease(u)); s.yaw = Math.atan2(CAT_UNDER.x - sp.top.x, CAT_UNDER.z - sp.top.z);
  } else if (s.ph === "leap") {
    u = clamp((t - s.t0) / 1.0, 0, 1);
    out.copy(CAT_UNDER); out.y += 0.85 * Math.sin(Math.PI * u); out.x -= 0.22 * Math.sin(Math.PI * u);
    s.yaw = -Math.PI / 2; s.lift = Math.sin(Math.PI * u);
  }
  return s;
}
/* drawing: the dropped coffee, a mug on its side and a puddle, from the world's record */
var DROP_G = null;
function dropRender(t){
  var r = DROPW.cur;
  var on = !!(r && t >= r.at && t < r.fix);
  if (!on) { if (DROP_G) DROP_G.visible = false; return; }
  if (!DROP_G) {
    DROP_G = new T.Group(); scene.add(DROP_G);
    var mat = M("#ffffff", { roughness:0.4 }); DROP_G.userData.mat = mat;
    var mug = new T.Group(); mug.position.set(0, 0.034, 0); mug.rotation.z = Math.PI / 2; DROP_G.add(mug);
    add(G.cyl, mat, 0.034, 0.085, 0.034, 0, 0, 0, mug, false);
    add(G.box, mat, 0.012, 0.04, 0.008, 0.04, 0.005, 0, mug, false);
    var pud = add(G.cyl, M("#5b3a22", { roughness:0.1, transparent:true, opacity:0.85 }), 0.16, 0.003, 0.11, 0.12, 0.002, 0.02, DROP_G, false);
    DROP_G.userData.pud = pud;
  }
  DROP_G.visible = true;
  DROP_G.position.copy(r.pos); DROP_G.rotation.y = r.rot;
  if (DROP_G.userData.col !== r.color) { DROP_G.userData.col = r.color; DROP_G.userData.mat.color.set(r.color); }
  /* the puddle spreads in the first second */
  var k = clamp((t - r.at) / 0.9, 0.15, 1); DROP_G.userData.pud.scale.set(0.16 * k, 0.003, 0.11 * k);
}
/* drawing: things the cat knocked over, from the world's record */
function fallRender(t){
  dropRender(t);
  var C = CATW.cup;
  PEOPLE.forEach(function(q){
    var c = q.cup; if (!c) return;
    var down = !!(C && C.q === q && t >= C.t0 && t < C.fix);
    if (down) {
      if (!q.cupFall) q.cupFall = c.position.clone();
      var u = clamp((t - C.t0) / 0.55, 0, 1), to = _ctA.set(-0.75, 0.04 - q.deskGroup.position.y, -0.18);
      c.position.lerpVectors(q.cupFall, to, u); c.position.y = lerp(q.cupFall.y, to.y, u * u);
      c.rotation.x = 1.5 * u; c.rotation.z = 0.6 * u;
    } else if (q.cupFall) { q.cupFall = null; c.rotation.set(0, 0, 0); c.position.set(-0.62, 0.81, -0.5); }
  });
  var TP = CATW.trophy;
  if (TROPHY) {
    if (TP && t >= TP.t0 && t < TP.fix) {
      var f = clamp((t - TP.t0) / 0.75, 0, 1), tg = TROPHY.tg, to2 = _ctB.set(1.05, -1.74 + 0.02, -0.2);
      tg.position.lerpVectors(TROPHY.base, to2, f); tg.position.y = lerp(TROPHY.base.y, to2.y, f * f);
      tg.rotation.z = TROPHY.rot.z - 1.45 * ease(f); tg.rotation.x = TROPHY.rot.x + 0.4 * f;
      TROPHY.shownDown = true;
    } else if (TROPHY.shownDown) { TROPHY.shownDown = false; TROPHY.tg.position.copy(TROPHY.base); TROPHY.tg.rotation.copy(TROPHY.rot); }
  }
  var TR = seasonFx.tree2, TW = CATW.tree;
  if (TR && TW && t >= TW.t0) {
    var e = t - TW.t0, rz = e < 0.8 ? 1.42 * (e / 0.8) * (e / 0.8) : t < TW.fix ? 1.42 : 1.42 * (1 - ease((t - TW.fix) / 1.2));
    TR.rotation.z = rz; TR.userData.shown = rz > 0;
  } else if (TR && TR.userData.shown) { TR.userData.shown = false; TR.rotation.z = 0; }
}
/* drawing: Pixel from the visit's segments and the clock */
var _ctP = new V3();
function renderCat(t, dt){
  fallRender(t);
  var s = catPosAt(t, _ctP);
  if (!s) { if (CAT.g) CAT.g.visible = false; return; }
  if (!CAT.g) { catBuild(); s = catPosAt(t, _ctP); }
  var g = CAT.g;
  g.position.copy(_ctP); g.visible = true;
  CAT.body.scale.y = 1; CAT.head.rotation.set(0, 0, 0);
  if (s.ph === "walk") { CAT.gait = s.d / 0.2 * Math.PI; catPose(t, "walk", 1); g.visible = Math.abs(g.position.x) < 4.4; }
  else if (s.ph === "toshelf") { CAT.gait = (t - s.t0) * 8; catPose(t, "walk", 1); }
  else if (s.ph === "hi") { catPose(t, "stand", 0); CAT.head.rotation.x = -0.45; }
  else if (s.ph === "nap") {
    /* a long nap on Debbie's desk: breathing, and every so often the head comes up to look around or a paw stretches */
    catPose(t, "lie", 0); CAT.body.scale.y = 1 + 0.025 * Math.sin(t * 2.2);
    var nu = t - s.t0, look = bump(nu % 41, 6, 11, 0.8), look2 = bump(nu % 67, 30, 34, 0.7), paw = bump(nu % 29, 14, 16.2, 0.5), paw2 = bump(nu % 53, 40, 42, 0.5);
    CAT.head.rotation.x = 0.15 - 0.35 * Math.max(look, look2);
    CAT.head.rotation.y = 0.2 * Math.sin(t * 0.3) + 0.6 * look * Math.sin(nu * 0.9) - 0.5 * look2;
    if (CAT.legs[0]) CAT.legs[0].rotation.x += -0.9 * paw;
    if (CAT.legs[1]) CAT.legs[1].rotation.x += -0.9 * paw2;
  }
  else if (s.ph === "swat") {
    catPose(t, "stand", 0);
    var sw = t - s.t0;
    CAT.legs[0].rotation.x = sw < 1.6 ? -0.9 - 0.5 * Math.sin(sw * 9) : 0;
    CAT.head.rotation.x = -0.2;
  } else catPose(t, "jump", s.lift);
  g.rotation.y = s.yaw;
  CAT.shadow.visible = s.ph === "walk" || s.ph === "hi";
}
(function(){
  var body = M("#ecebe7", { roughness:0.6 }), dark = M("#2b2e33", { roughness:0.5 }), paperM = M("#fbfbf8", { roughness:0.9 });
  /* two printers across the corridor, facing the hallway */
  [-1.3, -0.45].forEach(function(x){
    var g = new T.Group(); g.position.set(x, 0, 7.8); scene.add(g);
    aoDecal(g, 0, 0, 0.85, 0.7);
    add(G.box, body, 0.68, 0.6, 0.56, 0, 0.3, 0, g);
    add(G.box, dark, 0.6, 0.012, 0.012, 0, 0.42, -0.282, g, false);
    add(G.box, dark, 0.6, 0.012, 0.012, 0, 0.2, -0.282, g, false);
    add(G.box, M("#dcdbd6", { roughness:0.6 }), 0.62, 0.3, 0.52, 0, 0.75, 0, g);
    add(G.box, dark, 0.56, 0.035, 0.42, 0, 0.92, 0.02, g, false);
    add(G.box, dark, 0.36, 0.016, 0.2, 0, 0.66, -0.3, g, false);
    var panel = add(G.box, new T.MeshBasicMaterial({ color:0x3a7bd5, toneMapped:false }), 0.14, 0.01, 0.08, 0.2, 0.905, -0.23, g, false); elecReg(panel.material, 0.1);
    var led = add(G.box, new T.MeshBasicMaterial({ color:0x29c46b, toneMapped:false }), 0.025, 0.012, 0.012, 0.27, 0.86, -0.262, g, false);
    var sheet = add(G.box, paperM, 0.21, 0.004, 0.28, 0, 0.672, -0.28, g, false);
    led.userData.dyn = true; sheet.userData.dyn = true; panel.userData.dyn = true; sheet.visible = false;
    LIFE.printers.push({ g:g, led:led, sheet:sheet, spot:new V3(x, 0, 7.15), job:null });
  });
  /* a supply counter next to them: paper, and where the treats go */
  var cg = new T.Group(); cg.position.set(0.45, 0, 7.8); scene.add(cg);
  aoDecal(cg, 0, 0, 0.75, 0.6);
  add(G.box, oakMat, 0.6, 0.78, 0.48, 0, 0.39, 0, cg);
  add(G.box, M("#f7f5ef", { roughness:0.8 }), 0.22, 0.1, 0.3, 0.15, 0.83, 0.05, cg, false);
  add(G.box, M("#3d6fb0", { roughness:0.6 }), 0.22, 0.02, 0.3, 0.15, 0.89, 0.05, cg, false);
  LIFE.counter = { g:cg, spot:new V3(0.45, 0, 7.15) };
  var tray = new T.Group(); tray.position.set(-0.12, 0.79, -0.04); cg.add(tray);
  add(G.cyl, M("#d9dde2", { roughness:0.3, metalness:0.5 }), 0.17, 0.012, 0.17, 0, 0, 0, tray, false);
  var ck = M("#b07a3e", { roughness:0.8 }), ck2 = M("#5a3820", { roughness:0.8 });
  for (var i = 0; i < 9; i++) { var a = i * 2.4, rr = i ? 0.09 : 0; add(G.cyl, i % 3 ? ck : ck2, 0.035, 0.012, 0.035, Math.cos(a) * rr, 0.012, Math.sin(a) * rr, tray, false); }
  tray.traverse(function(o){ o.userData.dyn = true; }); tray.visible = false; LIFE.tray = tray;
  /* the delivery box: a new product sample */
  var bx = new T.Group(); bx.position.set(0.1, 0, 3.65); scene.add(bx);
  var card = M("#b98a55", { roughness:0.9 }), tape = M("#d9c39a", { roughness:0.6 });
  add(G.box, card, 0.62, 0.36, 0.42, 0, 0.18, 0, bx);
  add(G.box, M("#ffffff", { roughness:0.7 }), 0.2, 0.1, 0.005, 0.12, 0.22, -0.212, bx, false);
  var f1 = new T.Group(); f1.position.set(0, 0.36, -0.21); bx.add(f1); add(G.box, card, 0.62, 0.008, 0.21, 0, 0, 0.105, f1, false); add(G.box, tape, 0.08, 0.01, 0.21, 0, 0.002, 0.105, f1, false);
  var f2 = new T.Group(); f2.position.set(0, 0.36, 0.21); bx.add(f2); add(G.box, card, 0.62, 0.008, 0.21, 0, 0, -0.105, f2, false); add(G.box, tape, 0.08, 0.01, 0.21, 0, 0.002, -0.105, f2, false);
  add(G.box, M("#1d1f24", { roughness:0.4 }), 0.5, 0.06, 0.3, 0, 0.31, 0, bx, false);
  bx.traverse(function(o){ o.userData.dyn = true; }); bx.visible = false; LIFE.box = { g:bx, f1:f1, f2:f2 };
  /* the fireplace box that gets carried out (CARRY): long, brown, the brand on both sides */
  var cbx = new T.Group(); scene.add(cbx);
  var cbLabel = canvasTex(512, 256, function(c, w, h){
    c.fillStyle = "#b98a55"; c.fillRect(0, 0, w, h);
    c.fillStyle = "#E31837"; c.fillRect(0, 0, w, 46);
    c.fillStyle = "#ffffff"; c.font = "800 30px " + FONT; c.textAlign = "center"; c.textBaseline = "middle"; c.fillText("FRAGILE  ↑  THIS SIDE UP", w / 2, 24);
    c.fillStyle = "#2b2016"; c.font = "900 78px " + FONT; c.fillText("DIMPLEX", w / 2, 128);
    c.font = "700 32px " + FONT; c.fillText("Electric fireplace", w / 2, 194);
  });
  var cbCard = M("#b98a55", { roughness:0.9 }), cbSide = new T.MeshStandardMaterial({ map:cbLabel, roughness:0.85 });
  add(G.box, cbCard, 0.42, 0.5, 1.1, 0, 0, 0, cbx);
  add(G.box, M("#d9c39a", { roughness:0.6 }), 0.1, 0.006, 1.11, 0, 0.252, 0, cbx, false);
  [-1, 1].forEach(function(sd){ var lb = new T.Mesh(G.plane, cbSide); lb.scale.set(1.0, 0.46, 1); lb.position.set(sd * 0.212, 0, 0); lb.rotation.y = sd * Math.PI / 2; cbx.add(lb); });
  cbx.traverse(function(o){ o.userData.dyn = true; }); cbx.visible = false; CARRY_G = cbx;
  /* the fire alarm light on the tall left wall, above the wreath, only shown during a drill */
  var alg = new T.Group(); alg.position.set(-2.84, 2.62, 5.65); scene.add(alg);
  add(G.box, M("#d9d6cf", { roughness:0.6 }), 0.05, 0.2, 0.2, 0, 0, 0, alg, false);
  var lampM = new T.MeshStandardMaterial({ color:0xff2a2a, emissive:0xff0000, emissiveIntensity:2, roughness:0.3 });
  var lamp = new T.Mesh(G.cyl, lampM); lamp.scale.set(0.085, 0.06, 0.085); lamp.rotation.z = Math.PI / 2; lamp.position.set(0.045, 0.02, 0); alg.add(lamp);
  alg.userData.lamp = lamp; alg.traverse(function(o){ o.userData.dyn = true; }); alg.visible = false; DRILL_G = alg;
  /* a folded paper airplane (nose along +z) */
  var pgeo = new T.BufferGeometry(), pv = new Float32Array([
    0, 0, 0.13,  -0.075, 0.012, -0.09,  0, 0, -0.09,
    0, 0, 0.13,  0, 0, -0.09,  0.075, 0.012, -0.09,
    0, 0, 0.13,  0, -0.028, -0.09,  0, 0, -0.09]);
  pgeo.setAttribute("position", new T.BufferAttribute(pv, 3)); pgeo.computeVertexNormals();
  var pln = new T.Mesh(pgeo, new T.MeshStandardMaterial({ color:0xfbfaf6, roughness:0.85, side:T.DoubleSide }));
  pln.castShadow = true; pln.scale.setScalar(1.4);
  var plg = new T.Group(); plg.add(pln); scene.add(plg); plg.traverse(function(o){ o.userData.dyn = true; }); plg.visible = false; PLANE_G = plg;
  /* a house fly: dark body, red-brown eyes, two see-through wings that beat fast. A bit bigger than life so it reads on screen */
  var flg = new T.Group(), flm = M("#1d1b1a", { roughness:0.45 });
  add(G.sph, flm, 0.018, 0.014, 0.03, 0, 0, -0.006, flg, false);
  add(G.sph, M("#6e2a1c", { roughness:0.35 }), 0.017, 0.015, 0.014, 0, 0.003, 0.02, flg, false);
  var wgeo = new T.PlaneGeometry(0.032, 0.05); wgeo.translate(0.016, 0, -0.012); wgeo.rotateX(-Math.PI / 2);
  var wmat = new T.MeshStandardMaterial({ color:0xdfe8f0, transparent:true, opacity:0.45, roughness:0.2, side:T.DoubleSide, depthWrite:false });
  var wl = new T.Mesh(wgeo, wmat), wr = new T.Mesh(wgeo, wmat); wl.position.set(0.004, 0.012, 0); wr.position.set(-0.004, 0.012, 0); wr.scale.x = -1;
  flg.add(wl); flg.add(wr); flg.userData.wings = [wl, wr];
  /* the folder used to swat it */
  var fdg = new T.Group(); add(G.box, M("#2f6fb5", { roughness:0.7 }), 0.34, 0.016, 0.44, 0, 0, 0.15, fdg, false);
  scene.add(flg); scene.add(fdg); flg.traverse(function(o){ o.userData.dyn = true; }); fdg.traverse(function(o){ o.userData.dyn = true; });
  flg.visible = false; fdg.visible = false; FLY_G = flg; FLY_FOLDER = fdg;
  /* two crumpled paper balls for the paper basketball */
  HOOP_B = [0, 1].map(function(){ var m = add(G.lowSph, M("#f4f2ec", { roughness:0.9, flatShading:true }), 0.05, 0.045, 0.048, 0, 0, 0, scene); m.userData.dyn = true; m.visible = false; return m; });
  TOSS_B = [0, 1, 2, 3, 4, 5].map(function(){ var m = add(G.lowSph, M("#f4f2ec", { roughness:0.9, flatShading:true }), 0.07, 0.064, 0.068, 0, 0, 0, scene); m.material = m.material.clone(); m.userData.dyn = true; m.visible = false; return m; });
  /* a watering can */
  var can = new T.Group(); scene.add(can);
  var cm = M("#2a9d8f", { roughness:0.5 });
  add(G.cyl, cm, 0.07, 0.15, 0.07, 0, 0, 0, can, false);
  var sp = add(G.cyl, cm, 0.012, 0.18, 0.012, 0, 0.03, -0.1, can, false); sp.rotation.x = 1.0;
  can.traverse(function(o){ o.userData.dyn = true; }); can.visible = false; LIFE.can = can;
  /* a sheet of paper carried back from the printer */
  var sh = add(G.box, paperM, 0.21, 0.004, 0.28, 0, 0, 0, scene, false); sh.userData.dyn = true; sh.visible = false; LIFE.sheet = sh;
  /* per person: a jacket over the chair, a bag under the desk, a bag and an umbrella to carry, desk clutter, desk lamps */
  var lampOn = new T.MeshBasicMaterial({ color:0xffd98a, toneMapped:false }), lampOff = M("#3a3d42", { roughness:0.4 });
  PEOPLE.forEach(function(p, pi){
    if (p.guest || p.remote || !p.chairG) return;
    var jr = seeded(hkey("desk" + p.id) % 2147483646 + 1), choose = function(a){ return a[Math.floor(jr() * a.length)]; };
    var jc = M(choose(["#2a2b30", "#3b4a5e", "#5a4636", "#6b6f76", "#1d2a3a", "#7a2e35"]), { roughness:0.85 });
    if (p.id !== "luis") {
      var jk = new T.Group(); jk.position.set(0, 0.86, 0.36); jk.rotation.x = -0.1; p.chairG.add(jk);
      add(G.box, jc, 0.42, 0.34, 0.035, 0, 0.02, 0, jk, false);
      add(G.box, jc, 0.4, 0.06, 0.07, 0, 0.17, -0.02, jk, false);
      add(G.box, jc, 0.07, 0.3, 0.03, -0.18, -0.04, 0.03, jk, false); add(G.box, jc, 0.07, 0.3, 0.03, 0.18, -0.04, 0.03, jk, false);
      jk.traverse(function(o){ o.userData.dyn = true; }); p.jacket = jk;
      var bg = new T.Group(); bg.position.set(0.55, 0, -0.95); p.deskOuter.add(bg);
      add(G.box, M(choose(["#2b2420", "#3a2a22", "#1f1f22", "#5b4636", "#7a6a5a"]), { roughness:0.7 }), 0.32, 0.26, 0.14, 0, 0.13, 0, bg, false);
      add(G.box, M("#1b1b1d", { roughness:0.6 }), 0.2, 0.08, 0.02, 0, 0.3, 0, bg, false);
      bg.traverse(function(o){ o.userData.dyn = true; }); p.bagDesk = bg;
    }
    var cb = new T.Group(); scene.add(cb);
    add(G.box, M("#2b2420", { roughness:0.7 }), 0.3, 0.24, 0.12, 0, 0, 0, cb, false);
    cb.traverse(function(o){ o.userData.dyn = true; }); cb.visible = false; p.carryBag = cb;
    var um = new T.Group(); scene.add(um);
    var umM = M(choose(["#1d1f24", "#2f3f5c", "#7a2e35"]), { roughness:0.5 });
    add(G.cyl, umM, 0.035, 0.62, 0.035, 0, -0.34, 0, um, false);
    add(G.cyl, metalDark, 0.008, 0.12, 0.008, 0, -0.71, 0, um, false);
    um.traverse(function(o){ o.userData.dyn = true; }); um.visible = false; p.umbrella = um;
    /* desk clutter that piles up during the day */
    var cl = new T.Group(); p.deskGroup.add(cl);
    /* a little pile of printouts, well inside the desk top (they used to hang over the front edge) */
    var pp = add(G.box, paperM, 0.21, 0.01, 0.28, 0.66, 0.768, -0.62, cl, false); pp.rotation.y = 0.2;
    var pp2 = add(G.box, paperM, 0.21, 0.006, 0.28, 0.68, 0.776, -0.64, cl, false); pp2.rotation.y = -0.1;
    /* Carla runs the catalogues: her pile is two Dimplex catalogues, a fireplace on the cover */
    if (p.id === "carla") {
      var catSide = M("#f4f1ea", { roughness:0.8 });
      [[pp, 0], [pp2, 1]].forEach(function(e){
        var cover = new T.MeshStandardMaterial({ map:catalogCover(e[1]), roughness:0.55 });
        e[0].material = [catSide, catSide, cover, catSide, catSide, catSide];
        e[0].scale.y = 0.014;
      });
      pp2.position.y = 0.783;
    }
    var cup2 = add(G.cyl, M(choose(["#ffffff", "#e8d9c4", "#2f5d8a"]), { roughness:0.4 }), 0.037, 0.09, 0.037, -0.4, 0.808, -0.66, cl, false);
    cl.traverse(function(o){ o.userData.dyn = true; }); p.clutter = { g:cl, papers:[pp, pp2], cup:cup2 };
    if (p.cup) p.cupBase = p.cup.position.clone();
    /* a desk lamp on the far corner */
    var lp = new T.Group(); lp.position.set(0.74, 0.765, -1.02); p.deskGroup.add(lp);
    add(G.cyl, metalDark, 0.07, 0.015, 0.07, 0, 0.008, 0, lp, false);
    var arm = add(G.cyl, metalDark, 0.008, 0.36, 0.008, 0, 0.18, 0.03, lp, false); arm.rotation.x = 0.25;
    var shade = add(G.cyl, lampOff, 0.07, 0.07, 0.07, 0, 0.35, 0.12, lp, false); shade.rotation.x = 0.6;
    var pool2 = new T.Mesh(new T.CircleGeometry(0.24, 24), new T.MeshBasicMaterial({ color:0xffd98a, transparent:true, opacity:0, depthWrite:false, toneMapped:false, blending:T.AdditiveBlending }));
    pool2.rotation.x = -Math.PI / 2; pool2.position.set(-0.12, 0.0045, 0.3); lp.add(pool2);
    lp.traverse(function(o){ o.userData.dyn = true; }); p.lamp = { shade:shade, pool:pool2, on:false, mOn:lampOn, mOff:lampOff };
  });
})();

(function mergeLifts(){
  scene.children.forEach(function(outer){
    outer.children.forEach(function(lift){
      if (!lift.userData.lift) return;
      lift.updateMatrixWorld(true);
      var inv = lift.matrixWorld.clone().invert(), buckets = new Map(), victims = [];
      lift.traverse(function(o){
        if (!o.isMesh || o.isSkinnedMesh || Array.isArray(o.material) || o.renderOrder !== 0 || !o.visible) return;
        for (var a = o; a && a !== lift; a = a.parent) if (a.userData.dyn) return;
        var at = o.geometry.attributes; if (!at.position || !at.normal || !at.uv || Object.keys(at).length !== 3) return;
        var geo = o.geometry.clone().applyMatrix4(new T.Matrix4().multiplyMatrices(inv, o.matrixWorld));
        if (geo.index) geo = geo.toNonIndexed();
        var key = o.material.uuid + (o.castShadow ? "c" : "");
        (buckets.get(key) || buckets.set(key, { mat:o.material, cast:o.castShadow, geos:[] }).get(key)).geos.push(geo);
        victims.push(o);
      });
      victims.forEach(function(o){ o.parent.remove(o); });
      buckets.forEach(function(bk){ var mg = BufferGeometryUtils.mergeGeometries(bk.geos, false); if (!mg) return; var m = new T.Mesh(mg, bk.mat); m.castShadow = bk.cast; m.receiveShadow = true; lift.add(m); });
      lift.traverse(function(o){ o.userData.dyn = true; });
    });
  });
})();
(function freezeStatic(){
  scene.updateMatrixWorld(true);
  var groups = {}, victims = [];
  scene.traverse(function(o){
    if (!o.isMesh || o.isSkinnedMesh || o.userData.dyn || o.renderOrder !== 0 || Array.isArray(o.material) || !o.geometry.index) return;
    var a = o.geometry.attributes;
    if (!a.position || !a.normal || !a.uv || Object.keys(a).length !== 3) return;
    var key = o.material.uuid + (o.castShadow ? "c" : "") + (o.receiveShadow ? "r" : "");
    (groups[key] = groups[key] || { mat:o.material, cast:o.castShadow, recv:o.receiveShadow, geos:[] }).geos.push(o.geometry.clone().applyMatrix4(o.matrixWorld));
    victims.push(o);
  });
  victims.forEach(function(o){ o.parent.remove(o); });
  Object.keys(groups).forEach(function(k){
    var gr = groups[k], geo = gr.geos.length > 1 ? BufferGeometryUtils.mergeGeometries(gr.geos, false) : gr.geos[0];
    if (!geo) return;
    var m = new T.Mesh(geo, gr.mat);
    m.castShadow = gr.cast; m.receiveShadow = gr.recv; m.matrixAutoUpdate = false;
    scene.add(m);
  });
})();

/* ---------- characters: rigged, skinned mannequin with skeletal animation ---------- */
var MODEL_URL = "models/Xbot.glb";
/* pilot: real character models with hair and clothes, same Mixamo skeleton, so the same animations play on them */
var REAL_MODELS = {
  /* each person: an artist-made character, recoloured per garment to match how they dress */
  stephanie:{ url:"models/stephanie.glb", height:1.66, tint:{ Coat:"#2a2a2e", Shirt:"#1d1d20", Pants:"#26304a", SwappedShoes:"#3a3a3a" }, shoesFrom:{ model:"stephanieb", mesh:"Sneakers", hide:["Shoe"] }, glasses:true, ownHair:true, hairScale:[1.0, 0.86, 1.0], hairY:0.13, hairZ:-0.02 },
  luis:{ url:"models/luis.glb", height:1.76, wardBase:{ Shirt:"#34495e", Pants:"#4a4b3f", Shoes:"#1a1a1c" }, remap:[{ hue:[150, 215], to:"#34495e", minSat:0.05, midL:0.5 }, { hue:[0, 45], to:"#b98a68", minSat:0.12, midL:0.3, maxL:0.8 }] },
  carla:{ url:"models/carla.glb", height:1.64, tint:{ Shirt:"#e8b33a", Zipper:"#d9d4ca", Pants:"#2a2f3a", Sneakers:"#ffffff" }, ownHair:true, hairScale:[1.0, 0.88, 1.0], hairY:0.12, hairZ:-0.02 },
  erica:{ footDrop:0.065, url:"models/erica.glb", height:1.66, tint:{ Suit:"#a3a8b0", Shirt:"#a8adb5", Pants:"#1d1f24", SwappedShoes:"#1a1b1e" }, hair:"#6b4630", highlight:"#6b4630", len:1.45, curl:1.6, locks:22, thick:1.1, shoesFrom:{ model:"stephanieb", mesh:"Sneakers", hide:["Heels"] }, ownHair:true, hairScale:[1.0, 0.88, 1.0], hairY:0.12, hairZ:-0.02 },
  allyson:{ url:"models/allyson.glb", height:1.66, tint:{ Shirt:"#7a4d9e", Pants:"#2c2a33", Shoes:"#5a2830" }, ownHair:true, hairScale:[1.0, 0.88, 1.0], hairY:0.12, hairZ:-0.02 },
  debbie:{ footDrop:0.065, url:"models/debbie.glb", height:1.63, tint:{ Suit:"#2a2b30", Shirt:"#3a3b40", Pants:"#17181b", SwappedShoes:"#141518" }, shoesFrom:{ model:"stephanieb", mesh:"Sneakers", hide:["Heels"] }, footScale:0.84, ownHair:true, hairScale:[1.0, 0.88, 1.0], hairY:0.12, hairZ:-0.02, earrings:"#d4af5a" },
  olivia:{ footDrop:0.065, url:"models/olivia.glb", height:1.66, tint:{ Shirt:"#c9ad84", Pants:"#4a4f58", SwappedShoes:"#ecebe6" }, shoesFrom:{ model:"stephanieb", mesh:"Sneakers", hide:["Shoe"] }, ownHair:true, hairScale:[1.0, 0.88, 1.0], hairY:0.12, hairZ:-0.02, earrings:"#d4af5a" },
  /* Marissa uses Hana's character (a clearly female face; the old Ch38 model read as a man), in her own colours, hair and glasses */
  marissa:{ url:"models/hana.glb", height:1.65, tint:{ Cloth:"#4f7cc4", SwappedPants:"#2a2d35", Sneakers:"#ffffff" }, pantsFrom:{ model:"stephanieb", mesh:"Pants", hide:["Socks"] }, ownHair:true, hairScale:[1.0, 0.88, 1.0], hairY:0.12, hairZ:-0.02, glasses:true, glassesOff:[0, 1.8, -0.3] },
  nolan:{ url:"models/nolan.glb", height:1.8, tint:{ Suit:"#2b3a52", Shirt:"#e9eef4", Tie:"#8a2432", Pants:"#2b2f36", Shoes:"#ffffff" } },
  elena:{ footDrop:0.065, url:"models/elena.glb", height:1.65, tint:{ Shirt:"#b0476b", Pants:"#262a31", SwappedShoes:"#1a1b1e" }, shoesFrom:{ model:"stephanieb", mesh:"Sneakers", hide:["Heels"] }, footScale:0.92, earrings:"#d4af5a" },
  tessa:{ url:"models/stephanieb.glb", height:1.66, tint:{ Shirt:"#3e8e6a", Pants:"#2a2d35", Sneakers:"#ffffff" }, ownHair:true, hairScale:[1.0, 0.88, 1.0], hairY:0.12, hairZ:-0.02 },
  itsam:{ url:"models/grant.glb", height:1.77, tint:{ Shirt:"#2f6f9e", Pants:"#2a2d35", Sneakers:"#ffffff" }, ownHair:true, hairScale:[1.0, 0.9, 1.0], hairY:0.1, hairZ:-0.02 },
  grant:{ url:"models/grant.glb", height:1.79, tint:{ Shirt:"#6b6f76", Pants:"#23272e", Sneakers:"#ffffff" }, ownHair:true, hairScale:[1.0, 0.9, 1.0], hairY:0.1, hairZ:-0.02, glasses:true },
  hana:{ url:"models/hana.glb", height:1.62, tint:{ Cloth:"#d9d4c7", SwappedPants:"#2c313b", Sneakers:"#ffffff" }, pantsFrom:{ model:"stephanieb", mesh:"Pants", hide:["Socks"] }, ownHair:true, hairScale:[1.0, 0.88, 1.0], hairY:0.12, hairZ:-0.02, earrings:"#d4af5a" },
  stephanieb:{ url:"models/stephanieb.glb", height:1.66, tint:{ Shirt:"#17181b", Pants:"#2b2f36", Sneakers:"#d9d4ca" }, ownHair:true, hairScale:[1.02, 0.88, 1.02], hairY:0.12, hairZ:-0.02, earrings:"#d9dade", hoop:2.1, lips:"#a8101f", lipsAlpha:0.8, hair:"#3d2216", highlight:"#5c3522", curl:1.5, freq:0.45, len:1.25, locks:34, thick:1.45, hatScale:0.95, hatDrop:0.06, hairBack:0.2 }
};
var REAL = {}, CLIPS_R = {};
var CH_SCALE = 1.70 / 1.806;
var WALK_V = 1.26;      /* metres per second that match the walk clip at this scale, so feet do not slide */
var SEAT_DROP = 0.45;   /* hips drop from standing to the chair seat */
var BONE_NAMES = ["Hips","Spine","Spine1","Spine2","Neck","Head","HeadTop_End","LeftArm","LeftForeArm","LeftHand","LeftHandMiddle1","RightArm","RightForeArm","RightHand","RightHandMiddle1","LeftUpLeg","LeftLeg","LeftFoot","LeftToeBase","RightUpLeg","RightLeg","RightFoot","RightToeBase"];
var CHILD = { Spine:"Spine1", Spine1:"Spine2", Spine2:"Neck", Head:"HeadTop_End", LeftArm:"LeftForeArm", LeftForeArm:"LeftHand", LeftHand:"LeftHandMiddle1", RightArm:"RightForeArm", RightForeArm:"RightHand", RightHand:"RightHandMiddle1", LeftUpLeg:"LeftLeg", LeftLeg:"LeftFoot", LeftFoot:"LeftToeBase", RightUpLeg:"RightLeg", RightLeg:"RightFoot", RightFoot:"RightToeBase" };
var ORDER = ["Spine","Spine1","Spine2","Head","LeftUpLeg","LeftLeg","LeftFoot","RightUpLeg","RightLeg","RightFoot","LeftArm","LeftForeArm","LeftHand","RightArm","RightForeArm","RightHand"];

/* seated pose as aim directions in the character's own frame (x left, y up, z forward) */
var SEATED = {
  Spine:[0, 1, 0.07], Spine1:[0, 1, 0.09], Spine2:[0, 1, 0.1], Head:[0, 1, 0.24],
  LeftUpLeg:[0.1, -0.1, 1], LeftLeg:[0, -1, -0.06], LeftFoot:[0.05, -0.35, 1],
  RightUpLeg:[-0.1, -0.1, 1], RightLeg:[0, -1, -0.06], RightFoot:[-0.05, -0.35, 1],
  LeftArm:[0.13, -0.6, 0.75], LeftForeArm:[-0.25, 0.1, 1], LeftHand:[-0.06, -0.15, 1],
  RightArm:[-0.13, -0.6, 0.75], RightForeArm:[0.25, 0.1, 1], RightHand:[0.06, -0.15, 1]
};
var ACTS = {
  /* hands resting on the armrests, for rolling the chair around */
  armrest:{ LeftArm:[0.14, -1, 0.12], LeftForeArm:[0.12, -0.12, 1], RightArm:[-0.14, -1, 0.12], RightForeArm:[-0.12, -0.12, 1], Head:[0, 1, 0.08] },
  stretch:{ LeftArm:[0.25, 1, -0.05], LeftForeArm:[0.1, 1, 0], RightArm:[-0.25, 1, -0.05], RightForeArm:[-0.1, 1, 0], Head:[0, 1, -0.25] },
  /* the group stretch in the hallway: bend to each side, turn the chest with the arms open, march on the spot */
  sidebend:{ LeftArm:[0.2, 1, 0], LeftForeArm:[0.05, 1, 0], RightArm:[-0.2, 1, 0], RightForeArm:[-0.05, 1, 0], Spine1:[0, 1, 0], Spine2:[0, 1, 0] },
  twist:{ LeftArm:[1, 0.05, 0.1], LeftForeArm:[1, 0.05, 0.15], RightArm:[-1, 0.05, 0.1], RightForeArm:[-1, 0.05, 0.15] },
  march:{ LeftUpLeg:[0.08, -1, 0.05], LeftLeg:[0, -1, -0.05], RightUpLeg:[-0.08, -1, 0.05], RightLeg:[0, -1, -0.05], LeftArm:[0.15, -1, 0.1], LeftForeArm:[0.1, -0.2, 1], RightArm:[-0.15, -1, 0.1], RightForeArm:[-0.1, -0.2, 1] },
  /* raising a coffee cup for the toast */
  toast:{ RightArm:[-0.3, -0.1, 0.95], RightForeArm:[-0.05, 0.85, 0.5], Head:[0, 1, -0.08] },
  sip:{ RightArm:[-0.3, -0.5, 0.6], RightForeArm:[0.3, 0.9, 0.25], Head:[0, 1, -0.05] },
  phone:{ LeftArm:[0.15, -0.85, 0.4], LeftForeArm:[-0.3, 0.45, 1], RightArm:[-0.15, -0.85, 0.4], RightForeArm:[0.3, 0.45, 1], Head:[0, 1, 0.5] },
  headphones:{ RightArm:[-0.9, 0.25, 0.1], RightForeArm:[0.35, 1, 0.05] },
  swatch:{ RightArm:[-0.15, 0.15, 1], RightForeArm:[-0.05, 0.45, 1] },
  point:{ RightArm:[-0.1, 0.5, 1], RightForeArm:[-0.05, 0.6, 1], Head:[0, 1, -0.2] },
  wave:{ RightArm:[-0.9, 0.4, 0.2], RightForeArm:[-0.1, 1, 0.1] },
  /* a mission selfie: the phone held up and out in front, the other one leans in with a peace sign */
  throw:{ RightArm:[-0.3, 0.75, 0.2], RightForeArm:[-0.1, 0.9, 0.3], Head:[0, 1, 0.15] },
  selfie:{ RightArm:[-0.55, 0.62, 0.55], RightForeArm:[-0.2, 0.62, 0.76], RightHand:[0.05, 0.75, 0.66], Head:[0.1, 1, 0.05] },
  peace:{ RightArm:[-0.3, -0.35, 0.6], RightForeArm:[-0.05, 1, 0.15], Head:[-0.14, 1, 0.12] },
  talk:{ RightArm:[-0.2, -0.8, 0.45], RightForeArm:[0.1, 0.25, 1] },
  /* paper basketball: arm cocked by the head with the ball, then the shot (see the pose code) */
  hoop:{ RightArm:[-0.3, 0.75, -0.25], RightForeArm:[-0.1, 0.9, -0.2], Head:[0, 1, 0.1] },
  /* swatting a fly with a folder: arm up (this pose), then slammed down on the desk (see the pose code) */
  swat:{ RightArm:[-0.35, 0.7, 0.35], RightForeArm:[-0.1, 0.85, 0.45], Head:[0, 1, 0.45], Spine1:[0, 1, 0.16] },
  /* writing in a notebook on the desk (the forearm is fitted to the desk, the hand scribbles) */
  write:{ RightArm:[-0.12, -0.62, 0.72], LeftArm:[0.2, -0.65, 0.7], Spine1:[0, 1, 0.2], Spine2:[0, 1, 0.14], Head:[0, 1, 0.55] },
  /* eating lunch at the desk: fork from the box to the mouth */
  eat:{ RightArm:[-0.22, -0.55, 0.65], RightForeArm:[0.25, 0.6, 0.55], LeftArm:[0.2, -0.75, 0.55], LeftForeArm:[-0.1, -0.15, 1], Head:[0, 1, 0.35] },
  /* a yawn behind the hand */
  yawn:{ RightArm:[-0.22, -0.4, 0.62], RightForeArm:[0.28, 0.95, 0.15], Head:[0, 1, -0.32], Spine1:[0, 1, -0.05] },
  /* tired eyes after hours on the screen */
  rubeyes:{ LeftArm:[0.2, -0.45, 0.65], LeftForeArm:[-0.32, 0.9, 0.28], RightArm:[-0.2, -0.45, 0.65], RightForeArm:[0.32, 0.9, 0.28], Head:[0, 1, 0.3] },
  /* head in hands: Plytix is down, the printer jammed */
  facepalm:{ LeftArm:[0.2, -0.5, 0.7], LeftForeArm:[-0.3, 0.85, 0.4], RightArm:[-0.2, -0.5, 0.7], RightForeArm:[0.3, 0.85, 0.4], Head:[0, 1, 0.7], Spine1:[0, 1, 0.28] },
  /* "yes!" a little fist pump */
  fist:{ RightArm:[-0.35, -0.2, 0.55], RightForeArm:[0.05, 1, 0.2], Head:[0, 1, -0.1] },
  /* rubbing hands together to warm up */
  warmhands:{ LeftArm:[0.1, -0.75, 0.65], LeftForeArm:[-0.65, 0.25, 0.75], RightArm:[-0.1, -0.75, 0.65], RightForeArm:[0.65, 0.25, 0.75], Head:[0, 1, 0.2] },
  /* looking down at the keyboard for a second */
  lookdown:{ Head:[0, 1, 0.75] },
  /* tidying the desk before going home */
  tidy:{ LeftArm:[0.25, -0.6, 0.72], LeftForeArm:[0.1, -0.05, 1], RightArm:[-0.25, -0.6, 0.72], RightForeArm:[-0.1, -0.05, 1], Spine1:[0, 1, 0.2], Head:[0, 1, 0.5] },
  /* reaching into the printer for a jammed sheet */
  fixprinter:{ LeftArm:[0.12, -0.3, 1], LeftForeArm:[0, -0.35, 1], RightArm:[-0.12, -0.3, 1], RightForeArm:[0, -0.35, 1], Spine1:[0, 1, 0.45], Head:[0, 1, 0.6] },
  /* watering a plant */
  water:{ RightArm:[-0.15, -0.35, 1], RightForeArm:[0, -0.15, 1], Head:[0, 1, 0.45] },
  /* reaching up to hang an ornament on the tree */
  reach:{ RightArm:[-0.12, 0.55, 1], RightForeArm:[-0.04, 0.75, 0.8], Head:[0, 1, -0.3] },
  /* standing fist bump: the arm straight out toward the other fist */
  bump:{ RightArm:[-0.1, -0.6, 0.8], RightForeArm:[0, -0.12, 1], Head:[0, 1, 0.4] },
  /* looking out of the window */
  gazeup:{ Head:[0, 1, -0.22] },
  /* hand on the chin, thinking something through */
  chin:{ RightArm:[-0.25, -0.55, 0.6], RightForeArm:[0.22, 0.85, 0.32], Head:[0, 1, 0.18] },
  /* wiping the desk with a napkin after a spill */
  wipe:{ LeftArm:[0.3, -0.6, 0.72], LeftForeArm:[0.22, -0.05, 1], LeftHand:[0.08, -0.25, 1], Spine1:[0, 1, 0.2], Head:[0, 1, 0.45] },
  answer:{ RightArm:[-0.2, -0.8, 0.45], RightForeArm:[0.1, 0.3, 1] },
  leanBack:{ Spine1:[0, 1, -0.15], LeftArm:[0.8, 0.55, -0.15], LeftForeArm:[-0.6, 0.45, -0.4], RightArm:[-0.8, 0.55, -0.15], RightForeArm:[0.6, 0.45, -0.4] },
  vcall:{ LeftArm:[0.1, -1, 0.28], LeftForeArm:[0.18, -0.42, 0.9], RightArm:[-0.12, -1, 0.3], RightForeArm:[-0.12, -0.3, 0.95] },
  call:{ RightArm:[-0.55, -0.3, 0.25], RightForeArm:[0.45, 0.9, -0.1], Head:[0, 1, 0.05] },
  checklist:{ LeftArm:[0.15, -0.85, 0.4], LeftForeArm:[-0.3, 0.5, 1], RightArm:[-0.15, -0.85, 0.4], RightForeArm:[0.3, 0.4, 1], Head:[0, 1, 0.45] },
  wobble:{ Spine1:[0, 1, -0.5], Spine2:[0, 1, -0.4], Head:[0, 1, -0.35], LeftArm:[0.85, 0.8, 0.15], LeftForeArm:[0.3, 1, 0.1], RightArm:[-0.85, 0.8, 0.15], RightForeArm:[-0.3, 1, 0.1] },
  leanFire:{},
  /* turned toward someone to chat: hands come off the keyboard and rest on the lap, one of them gestures a little */
  turn:{ LeftArm:[0.1, -1, 0.28], LeftForeArm:[0.18, -0.42, 0.9], RightArm:[-0.12, -1, 0.3], RightForeArm:[-0.12, -0.3, 0.95] }
};

var _a = new V3(), _b = new V3(), _d = new V3(), _t = new V3(), _q = new T.Quaternion(), _wq = new T.Quaternion(), _pq = new T.Quaternion(), _rq = new T.Quaternion(), UP = new V3(0, 1, 0);
var SCR = [0, 0, 0];
/* right hand on the mouse, to the right of the keyboard */
var MOUSE_POSE = { RightArm:[-0.32, -0.62, 0.7], RightForeArm:[-0.22, 0.02, 1], RightHand:[-0.08, -0.2, 1] };
function v3a(a, x, y, z){ a[0] = x; a[1] = y; a[2] = z; return a; }
/* seated fit: bone lengths are measured once per person, heights are read live from the posed skeleton */
var _fa = new V3(), _fb = new V3(), FIT = [0, 0, 0];
var ANKLE_Y = 0.095, TOE_Y = 0.03, WRIST_Y = 0.805;
/* a different outfit every day. Each person gets a "look" for the day (neutral, earthy, cool, bold, soft, smart,
   all black, denim), and every piece of clothing takes a colour from that look, so the outfit matches.
   Now and then (about 1 day in 8) they wear their usual clothes. Winter looks are deeper and warmer. */
var DAY_LOOKS = {
  neutral:{ top:["#f2f0eb", "#d9d4c7", "#c9b89c", "#e8e2d6", "#b9b2a5", "#ffffff"], pants:["#1d1f24", "#3a3330", "#5b5f66", "#8a8070"], jacket:["#6b6f76", "#a3a8b0", "#5a4636", "#2a2b30"], shoe:["#1a1b1e", "#ecebe6", "#5a3a26"] },
  earthy:{ top:["#c8553d", "#b07a3a", "#6b8f71", "#8a5a3c", "#c9ad84", "#9a6b4a", "#7a7a3a"], pants:["#3a3330", "#4a4a32", "#5a4636", "#c2b28f", "#26292f"], jacket:["#5a4636", "#6b5a3a", "#3b4a3a", "#8a6a4a"], shoe:["#5a3a26", "#3a2a1e", "#8a6a4a"] },
  cool:{ top:["#3d6fb0", "#8a9bb0", "#2f5d8a", "#5a7a9a", "#a8c0d8", "#2a9d8f", "#4a6a8a"], pants:["#1b2a3f", "#26304a", "#2c313b", "#4a5566"], jacket:["#3b4a5e", "#2a2b30", "#6b7a8a", "#a3a8b0"], shoe:["#1a1b1e", "#3b4a5e", "#ecebe6"] },
  bold:{ top:["#b0476b", "#e2ac2f", "#9c2f3a", "#7a4d9e", "#2a9d8f", "#d9603b", "#c43d5a", "#3a7d44"], pants:["#1d1f24", "#26304a", "#2c313b"], jacket:["#2a2a2e", "#7a2e35", "#1d1f24"], shoe:["#1a1b1e", "#ecebe6", "#7a2e35"] },
  soft:{ top:["#e8c4c4", "#c4d4e8", "#d4e8d0", "#efe0b8", "#d8c8e8", "#f2d6c0", "#c8e0dc"], pants:["#5b5f66", "#8a8070", "#c2b28f", "#26304a"], jacket:["#d9d4c7", "#a3a8b0", "#c9b89c"], shoe:["#ecebe6", "#d9d4ca", "#8a6a4a"] },
  smart:{ top:["#ffffff", "#e9eef4", "#a8c0d8", "#f2f0eb", "#1d1d20"], pants:["#1d1f24", "#2b2f36", "#26304a", "#4a4f58"], jacket:["#2a2b30", "#2b3a52", "#4a4d52", "#3a3b40"], shoe:["#1a1b1e", "#3a2a1e"] },
  black:{ top:["#1d1d20", "#2a2b30", "#141416"], pants:["#141416", "#1d1f24"], jacket:["#2a2a2e", "#141416"], shoe:["#141518", "#1a1b1e"] },
  denim:{ top:["#f2f0eb", "#ffffff", "#c8553d", "#2a2b30", "#e2ac2f", "#8a9bb0"], pants:["#3a5a8a", "#2f4a73", "#4a6a96", "#26304a"], jacket:["#3a5a8a", "#5a4636", "#2a2b30"], shoe:["#ecebe6", "#5a3a26", "#1a1b1e"] }
};
var WINTER_LOOKS = {
  knit:{ top:["#5a2a2f", "#8a2f3a", "#6b4a35", "#7a6a5a", "#c9b89c", "#e8e0d0"], pants:["#1d1f24", "#3a3330", "#2c313b"], jacket:["#5a4636", "#2a2b30", "#6b5a3a"], shoe:["#3a2a1e", "#1a1b1e", "#5a3a26"] },
  forest:{ top:["#3b4a3a", "#2f4a3a", "#4a5a3a", "#6b7a5a"], pants:["#2a2b30", "#3a3330", "#4a4a32"], jacket:["#3b4a3a", "#2a2b30", "#5a4636"], shoe:["#3a2a1e", "#1a1b1e"] },
  navy:{ top:["#2f3f5c", "#1f2a3a", "#4a5a7a", "#c9b89c"], pants:["#1b2a3f", "#2c313b", "#4a4f58"], jacket:["#1f2a3a", "#2f3f5c", "#6b6f76"], shoe:["#1a1b1e", "#3a2a1e"] },
  plum:{ top:["#4a3a5c", "#6a3a5a", "#8a2f3a", "#d8c8e8"], pants:["#1d1f24", "#2c2a33"], jacket:["#2a2a2e", "#4a3a5c"], shoe:["#1a1b1e", "#5a2830"] }
};
function dayOutfitSeed(p, salt){
  /* ?outfit=3 jumps 3 days ahead, to preview other outfits */
  var d = worldDate(), m = /[?&]outfit=(\d+)/.exec(location.search || "");
  var key2 = d.getFullYear() * 1000 + d.getMonth() * 40 + d.getDate() + (m ? +m[1] * 37 : 0);
  var hs = 7; (p.id + salt).split("").forEach(function(ch){ hs = (hs * 31 + ch.charCodeAt(0)) % 100003; });
  var r = seeded((key2 * 4801 + hs * 7919) % 2147483646 + 1); r(); r(); return r;
}
function dayLook(p){
  var r = dayOutfitSeed(p, "#look"), mo = worldDate().getMonth(), winter = mo >= 10 || mo <= 2;
  var usual = r() < 0.12, pool = winter && r() < 0.6 ? WINTER_LOOKS : DAY_LOOKS, names = Object.keys(pool);
  var nm = names[Math.floor(r() * names.length)];
  return { usual:usual, name:nm, look:pool[nm] };
}
/* wardrobe (LOCAL PROTOTYPE, 10 Dec): anyone can recolour anyone's clothes from their card. For now it lives in this
   browser only (localStorage); the shared version will read and write the same map from Supabase */
/* a change lasts only that day: the map is stamped with the date, and the next morning the outfit of the day takes over again */
function wardDay(){ return SIM.day ? SIM.day.y + "-" + SIM.day.mo + "-" + SIM.day.d : new Intl.DateTimeFormat("en-CA", { timeZone:"America/Toronto" }).format(new Date()).replace(/-0/g, "-"); }
var WARDROBE = (function(){ try { return JSON.parse(localStorage.getItem("vo_wardrobe") || "{}"); } catch (e) { return {}; } })();
function wardToday(){ if (WARDROBE._day !== wardDay()) WARDROBE = { _day:wardDay() }; return WARDROBE; }
function wardSave(){ localStorage.setItem("vo_wardrobe", JSON.stringify(WARDROBE)); }
/* 10 Dec (Luis): real clothes, not a clown show. Each garment gets the colours people actually wear (neutrals first),
   starting with the person's usual colour, plus the colours the outfit of the day already uses for that kind */
var WARD_REAL = {
  top:   ["#f4f2ec","#e9e4d8","#c9c9c9","#8a8f98","#4a4d52","#17181b","#2b3a52","#9db7d5","#4f6d8f","#a3b18a","#5b6b3a","#2f4a3a","#6e2a35","#b58b5e","#d6c3a3","#d8a7a7","#c9a24a"],
  pants: ["#17181b","#2c2e33","#4a4d52","#7d8188","#1f2a44","#2e3f5c","#4d6585","#c8b48f","#a8875c","#6b4a2e","#3e2b1e","#4f5536","#e6e0d2"],
  jacket:["#17181b","#2c2e33","#5e6168","#a3a8b0","#1f2a44","#b08a5b","#7a5638","#3e2b1e","#4f5536","#5e2430","#d2c2a4","#ece6da"],
  shoe:  ["#141414","#f3f1ea","#5a3a22","#3a2618","#a87a4f","#6b6f76","#1f2a44","#e6dcc8"],
  tie:   ["#1f2a44","#6e2a35","#141414","#5e6168","#2f4a3a","#8a6d3b"],
  zip:   ["#c9ccd1","#c9a24a","#141414","#f3f1ea"]
};
function wardKind(key){ return /Pants|Shorts/.test(key) ? "pants" : /Suit|Coat/.test(key) ? "jacket" : /Shoe|Sneaker/.test(key) ? "shoe" : /Tie/.test(key) ? "tie" : /Zipper/.test(key) ? "zip" : "top"; }
function wardPal(p, key, base){
  var kind = wardKind(key), seen = {}, out = [];
  var day = [];
  [DAY_LOOKS, WINTER_LOOKS].forEach(function(pool){ Object.keys(pool).forEach(function(n){ (pool[n][kind] || []).forEach(function(c){ day.push(c); }); }); });
  [base].concat(WARD_REAL[kind], day).forEach(function(c){ var k = String(c).toLowerCase(); if (!seen[k] && out.length < 24) { seen[k] = 1; out.push(c); } });
  return out;
}
var WARD_NAMES = { Shirt:"Shirt", Cloth:"Top", Coat:"Coat", Suit:"Jacket", Pants:"Pants", SwappedPants:"Pants", Shoes:"Shoes", SwappedShoes:"Shoes", Sneakers:"Shoes", Tie:"Tie", Zipper:"Zipper" };
function wardBases(p){ var c = REAL_MODELS[p.model] || {}; return c.tint || c.wardBase || {}; }
function wardKeys(p){ return Object.keys(wardBases(p)); }
/* what they wear now: today's pick, else the look of the day (Luis's pants and shoes keep their own colour) */
function wardCur(p, k){ var c = REAL_MODELS[p.model], W = wardToday(); if (c.wardBase && k !== "Shirt") return (W[p.id] && W[p.id][k]) || c.wardBase[k]; return dayTint(p, k, wardBases(p)[k]); }
function wardApply(p){
  if ((REAL_MODELS[p.model] || {}).wardBase) { luisRepaint(p); return; }
  var tint = (REAL_MODELS[p.model] || {}).tint; if (!tint || !p.root) return;
  p.root.traverse(function(o){
    if (!o.isSkinnedMesh) return;
    var key = Object.keys(tint).find(function(k){ return o.name.indexOf(k) >= 0; });
    if (key) wardMat(o, p, key, tint[key]);
  });
}
/* paint one garment. The fabric stays (folds, seams: it still looks like real clothes) but in grey, so the garment's
   own colour no longer tints the new one (khaki came out olive), and the grey is evened out to the garment's average
   tone, measured only where the garment's UVs land on the texture, so the colour picked is the colour you see */
function garmentGray(o){
  if ("gray" in o.userData) return o.userData.gray;
  var src = o.userData.map0, out = null;
  try {
    var img = src && src.image, uv = o.geometry.attributes.uv;
    if (img && uv) {
      var W = Math.min(512, img.width || 512), H = Math.min(512, img.height || 512);
      var cv = document.createElement("canvas"); cv.width = W; cv.height = H;
      var cx = cv.getContext("2d"); cx.drawImage(img, 0, 0, W, H);
      var id = cx.getImageData(0, 0, W, H), d = id.data;
      var lin = function(v){ return Math.pow(v / 255, 2.2); };
      var sum = 0, n = 0, step = Math.max(1, Math.floor(uv.count / 3000));
      for (var k = 0; k < uv.count; k += step) {
        var u = uv.getX(k) % 1, v = uv.getY(k) % 1; if (u < 0) u += 1; if (v < 0) v += 1;
        var x = Math.min(W - 1, Math.floor(u * W)), y = Math.min(H - 1, Math.floor((src.flipY ? 1 - v : v) * H)), q = (y * W + x) * 4;
        sum += 0.2126 * lin(d[q]) + 0.7152 * lin(d[q + 1]) + 0.0722 * lin(d[q + 2]); n++;
      }
      var avg = n ? Math.max(sum / n, 0.01) : 0;
      if (avg) {
        /* grey copy scaled so the garment's average is mid tone 1.0 in linear, capped so highlights do not blow out */
        var gain = Math.min(1 / avg, 12);
        for (var q2 = 0; q2 < d.length; q2 += 4) {
          var L = (0.2126 * lin(d[q2]) + 0.7152 * lin(d[q2 + 1]) + 0.0722 * lin(d[q2 + 2])) * gain;
          var g = Math.round(255 * Math.pow(Math.min(L, 1), 1 / 2.2)); d[q2] = d[q2 + 1] = d[q2 + 2] = g;
        }
        cx.putImageData(id, 0, 0);
        out = new T.CanvasTexture(cv);
        out.flipY = src.flipY; out.colorSpace = src.colorSpace; out.wrapS = src.wrapS; out.wrapT = src.wrapT; out.channel = src.channel;
      }
    }
  } catch (e) { out = null; }
  return (o.userData.gray = out);
}
function wardMat(o, p, key, base){
  var W = wardToday(), picked = W[p.id] && W[p.id][key], m = o.material;
  if (!("map0" in o.userData)) o.userData.map0 = m.map || null;
  var want = picked ? (o.userData.map0 ? garmentGray(o) : null) : o.userData.map0;
  if (m.map !== want) { m.map = want; m.needsUpdate = true; }
  m.color.set(dayTint(p, key, base));
}
function wardRender(p){
  var box = document.getElementById("ward"); if (!box) return;
  var keys = wardKeys(p);
  if (!keys.length) { box.hidden = true; return; }
  box.hidden = false;
  var mine = wardToday()[p.id] || {}, tint = wardBases(p);
  box.innerHTML = '<p class="ask-h">Wardrobe</p>' + keys.map(function(k){
    var cur = wardCur(p, k);
    return '<div class="wrow"><span>' + (WARD_NAMES[k] || k) + '</span><div class="wsw">' + wardPal(p, k, tint[k]).map(function(c){
      return '<button type="button" data-k="' + k + '" data-c="' + c + '" style="background:' + c + '" class="' + (c.toLowerCase() === String(cur).toLowerCase() ? "on" : "") + '" aria-label="' + (WARD_NAMES[k] || k) + ' ' + c + '"></button>';
    }).join("") + '</div></div>';
  }).join("") + (Object.keys(mine).length ? '<button type="button" class="wreset" id="wReset">Back to today’s outfit</button>' : '') + '<p class="wnote">Changes last until the end of the day.</p>';
  box.querySelectorAll("[data-k]").forEach(function(b){ b.onclick = function(){
    var W = wardToday(); (W[p.id] = W[p.id] || {})[b.dataset.k] = b.dataset.c;
    wardSave(); wardApply(p); wardRender(p);
  }; });
  var r = document.getElementById("wReset");
  if (r) r.onclick = function(){ delete wardToday()[p.id]; wardSave(); wardApply(p); wardRender(p); };
}
/* ---------- reactions ----------
   A viewer opens someone's card and asks them to wave, clap, cheer or dance. Seated people stand up, the chair
   rolls aside, they step out toward the aisle and turn around, do it, then go back and sit down. Standing people
   just do it where they are. The reaction is one event (who, what, world time it started), so it can later be
   shared with every screen as is. It only changes how the person is drawn, never the director's state. */
var EMOTES = {
  wave:{ label:"Wave", e:"👋", dur:5 },
  clap:{ label:"Clap", e:"👏", dur:6 },
  cheer:{ label:"Cheer", e:"🙌", dur:6.6 },
  dance:{ label:"Dance", e:"💃", dur:10.6 }
};
var EMO_IN = 1.5, EMO_OUT = 1.5, _emoV = new V3(), _emoW = new V3();
function emoteFree(p){
  if (!p || p.guest || p.remote || !p.root || !p.root.visible) return false;
  return p.state === "sit" || p.state === "stay" || p.state === "visit";
}
function emoteStart(p, n, t0){
  if (!emoteFree(p) || !EMOTES[n]) return false;
  var seated = p.state === "sit";
  p.emo = { n:n, t0:t0 === undefined ? WT() : t0, st:p.state, seated:seated, D:EMOTES[n].dur + (seated ? EMO_IN + EMO_OUT : 0.8) };
  return true;
}
/* weights at world time t: up = standing up out of the chair, out = stepped into the aisle and turned around,
   pw = the move itself, u = seconds into the move */
function emoteAt(p, t){
  var e = p.emo, o = emoteAt.o;
  o.on = false; o.up = 0; o.out = 0; o.pw = 0; o.u = 0;
  if (!e) return o;
  var k = t - e.t0;
  if (k < 0) return o;
  if (k > e.D || p.state !== e.st || !p.root.visible) { p.emo = null; emoteEnd(p); return o; }
  o.on = true;
  if (e.seated) {
    o.up = clamp(k / 0.7, 0, 1) * clamp((e.D - k) / 0.7, 0, 1);
    o.out = clamp((k - 0.45) / 0.95, 0, 1) * clamp((e.D - 0.45 - k) / 0.95, 0, 1);
    o.pw = bump(k, EMO_IN - 0.2, e.D - EMO_OUT + 0.2, 0.35);
    o.u = k - EMO_IN;
  } else {
    o.up = 0; o.out = 0;
    o.pw = bump(k, 0, e.D, 0.4);
    o.u = k - 0.4;
  }
  return o;
}
emoteAt.o = { on:false, up:0, out:0, pw:0, u:0 };
function emoteEnd(p){
  p.emoW = 0; p.emoYaw = 0; p.emoY = 0; p.emoKnee = 0; p.emoTilt = 0; p.emoMute = 0;
  if (p.chairG && p.chairBase && !(p.roll > 0.01)) p.chairG.position.copy(p.chairBase);
}
/* drawing, after the body is placed for the frame: out of the chair, chair aside, a step toward the aisle */
function emoteTick(p, t, dt){
  var s = emoteAt(p, t);
  if (!s.on) { if (p.emoW) emoteEnd(p); return; }
  var r = p.rig, up = ease(s.up), out = ease(s.out);
  p.emoW = s.pw; p.emoMute = Math.max(s.up, s.out, s.pw);
  p.smileUntil = t + 0.5;
  if (p.emo.seated) {
    r.sit = Math.min(r.sit, 1 - up);
    p.typeAmp = 0; p.mouseAmp = 0;
    p.swivel = lerp(p.swivel || 0, 0, 1 - Math.exp(-dt * 6)); if (p.chairG) p.chairG.rotation.y = p.swivel;
    /* the chair rolls back and to the side, out of the way */
    if (p.chairG && p.chairBase && p.chairG.parent && !(p.roll > 0.01)) {
      p.chairG.parent.localToWorld(_emoW.copy(p.chairBase));
      /* to the side away from whoever they turn to (or toward the back of the room) */
      var csd = p.emo.to && p.emo.to.root ? (p.emo.to.root.position.z > p.seat.z ? -1 : 1) : 1;
      _emoW.x -= p.side * 0.3 * up; _emoW.z += 0.62 * csd * up;
      p.chairG.position.copy(p.chairG.parent.worldToLocal(_emoW));
    }
    /* one step toward the aisle, turned to face it */
    p.root.position.x -= p.side * 0.5 * out;
    p.emoYaw = Math.PI * out;
    /* greeting someone: turn toward them instead of straight to the aisle */
    if (p.emo.to && p.emo.to.root) {
      var to = p.emo.to.root.position, want = Math.atan2(to.x - p.root.position.x, to.z - p.root.position.z) - p.heading, dw = Math.atan2(Math.sin(want - Math.PI), Math.cos(want - Math.PI));
      p.emoYaw = (Math.PI + dw) * out;
    }
  } else p.emoYaw = 0;
  /* the dance moves side to side and spins once at the end */
  var mv = emoteBody(p, t, s), side = mv.x;
  if (side) { var hd = p.heading + p.emoYaw; p.root.position.x += Math.cos(hd) * side; p.root.position.z -= Math.sin(hd) * side; }
  p.emoYaw += mv.spin;
  p.emoY = mv.y; p.emoKnee = mv.knee; p.emoTilt = mv.tilt;
}
/* whole body: sideways shift (m, positive to their left), extra turn, height (jumps and knee bends) */
function emoteBody(p, t, s){
  var o = emoteBody.o, u = s.u, w = s.pw, n = p.emo.n;
  o.x = 0; o.spin = 0; o.y = 0; o.knee = 0; o.tilt = 0;
  if (w <= 0.001) return o;
  if (n === "dance") {
    var bt = Math.max(0, u) / MAC_B;
    if (bt < 12) { o.knee = 0.16 * Math.abs(Math.sin(Math.PI * bt)); o.x = 0.025 * Math.sin(Math.PI * bt); o.tilt = 0.025 * Math.sin(Math.PI * bt); }
    else if (bt < 15) { var hs = Math.sin(Math.PI * (bt - 12)); o.x = 0.07 * hs; o.tilt = 0.07 * hs; o.knee = 0.22; }
    else {
      /* the "hey!" hop with a quarter turn */
      var hb = bt - 15;
      if (hb < 0.3) o.knee = 0.22 + 0.5 * ease(hb / 0.3);
      else if (hb < 0.9) { var ha = (hb - 0.3) / 0.6; o.y = 0.13 * Math.sin(Math.PI * ha); o.knee = 0.72 * (1 - ease(ha / 0.3)); }
      else o.knee = 0.45 * Math.sin(Math.PI * clamp((hb - 0.9) / 0.8, 0, 1));
      o.spin = Math.PI / 2 * ease(clamp((hb - 0.25) / 0.7, 0, 1));
    }
  } else if (n === "cheer") {
    if (u < 3.6) {
      /* three jumps: crouch, up, land soft */
      var c = (Math.max(0, u) % 1.2) / 1.2;
      if (c < 0.28) o.knee = ease(c / 0.28) * 0.9;
      else if (c < 0.68) { var a = (c - 0.28) / 0.4; o.y = 0.2 * Math.sin(Math.PI * a); o.knee = 0.9 * (1 - ease(a / 0.25)) + 0.15 * a; }
      else if (c < 0.85) o.knee = 0.7 * Math.sin(Math.PI * (c - 0.68) / 0.34);
      else o.knee = 0.7 * Math.sin(Math.PI * (c - 0.68) / 0.34) * clamp((1 - c) / 0.15, 0, 1);
    } else o.knee = 0.2 * Math.abs(Math.sin((u - 3.6) * 5.5));
  } else if (n === "clap") {
    o.knee = 0.12 * Math.abs(Math.sin(u * Math.PI * 1.6));
  } else if (n === "wave") {
    o.tilt = 0.03 * Math.sin(u * 3);
  }
  o.x *= w; o.spin *= clamp(w * 3, 0, 1); o.y *= w; o.knee *= w; o.tilt *= w;
  /* knees bent lower the hips: thigh and shin tilt the same angle */
  var ang = Math.atan(0.6 * o.knee), lg = 0.86 * (p.scale || 1);
  o.y -= lg * (1 - Math.cos(ang));
  return o;
}
emoteBody.o = { x:0, spin:0, y:0, knee:0, tilt:0 };
/* the limbs, after everything else has posed the body (aim directions: x to their left, y up, z forward) */
function emotePose(p, t, b, rq){
  if (!p.emo || !(p.emoW > 0.001)) return;
  var s = emoteAt(p, t); if (!s.on) return;
  var w = s.pw, u = s.u, n = p.emo.n, kn = p.emoKnee || 0, A = function(bn, x, y, z, ww){ aim(b[bn], b[CHILD[bn]], [x, y, z], (ww === undefined ? 1 : ww) * w, rq); };
  /* legs: straight under the body, knees forward when they bend, feet flat */
  if (kn > 0.01 || n === "dance" || n === "cheer") {
    var sx = n === "dance" ? 0.12 : 0.08;
    A("LeftUpLeg", sx * 0.5, -1, 0.6 * kn); A("LeftLeg", 0, -1, -0.6 * kn); A("LeftFoot", 0.06, -0.55, 1);
    A("RightUpLeg", -sx * 0.5, -1, 0.6 * kn); A("RightLeg", 0, -1, -0.6 * kn); A("RightFoot", -0.06, -0.55, 1);
  }
  if (n === "wave") {
    /* a big friendly wave from the elbow, the body leaning into it */
    var sw = Math.sin(u * 8.5);
    A("RightArm", -0.78, 0.62, 0.22); A("RightForeArm", -0.12 + 0.42 * sw, 1, 0.12); A("RightHand", -0.1 + 0.5 * sw, 1, 0.25);
    A("LeftArm", 0.16, -1, 0.05, 0.7); A("LeftForeArm", 0.05, -0.75, 0.6, 0.7);
    A("Spine1", -0.08, 1, -0.02); A("Head", 0.1 + 0.04 * Math.sin(u * 3), 1, 0.05);
  } else if (n === "clap") {
    /* claps in front of the chest, then over the head for the big finish */
    var hi = ease(clamp((u - 3.4) / 0.5, 0, 1)), rate = u < 3.4 ? 3.1 : 3.8;
    var c = 1 - Math.pow(Math.abs(Math.sin(u * Math.PI * rate)), 0.55);
    A("LeftArm", lerp(0.32, 0.22, hi), lerp(-0.5, 1, hi), lerp(0.8, 0.22, hi)); A("RightArm", -lerp(0.32, 0.22, hi), lerp(-0.5, 1, hi), lerp(0.8, 0.22, hi));
    A("LeftForeArm", lerp(-0.12, -0.7, c), lerp(0.45, 1.3, hi), lerp(1, 0.6, c) * (1 - 0.6 * hi)); A("RightForeArm", -lerp(-0.12, -0.7, c), lerp(0.45, 1.3, hi), lerp(1, 0.6, c) * (1 - 0.6 * hi));
    A("LeftHand", lerp(-0.2, -1, c), 0.6, 0.6); A("RightHand", lerp(0.2, 1, c), 0.6, 0.6);
    A("Head", 0, 1, 0.06 + 0.1 * c * (1 - hi) - 0.18 * hi);
  } else if (n === "cheer") {
    if (u < 3.6) {
      /* arms swing back on the crouch and shoot up into a V on the jump */
      var cc = (Math.max(0, u) % 1.2) / 1.2, upA = cc < 0.28 ? 0 : cc < 0.42 ? ease((cc - 0.28) / 0.14) : cc < 0.85 ? 1 : 1 - ease((cc - 0.85) / 0.15) * 0.6;
      A("LeftArm", lerp(0.25, 0.5, upA), lerp(-0.9, 0.85, upA), lerp(-0.35, 0.15, upA)); A("RightArm", -lerp(0.25, 0.5, upA), lerp(-0.9, 0.85, upA), lerp(-0.35, 0.15, upA));
      A("LeftForeArm", lerp(0.1, 0.42, upA), lerp(-0.9, 1, upA), lerp(-0.1, 0.1, upA)); A("RightForeArm", -lerp(0.1, 0.42, upA), lerp(-0.9, 1, upA), lerp(-0.1, 0.1, upA));
      A("Spine1", 0, 1, lerp(0.25, -0.08, upA)); A("Head", 0, 1, lerp(0.2, -0.3, upA));
    } else {
      /* then the fist pumps */
      var fp = Math.abs(Math.sin((u - 3.6) * 5.5));
      A("RightArm", -0.55, 0.5 + 0.35 * fp, 0.25); A("RightForeArm", -0.12, 1, 0.1 - 0.3 * fp);
      A("LeftArm", 0.3, -0.35, 0.7); A("LeftForeArm", -0.3, 0.9, 0.3);
      A("Head", 0, 1, -0.2 + 0.1 * fp);
    }
  } else if (n === "dance") {
    var bt2 = Math.max(0, u) / MAC_B;
    macArm(p, b, rq, bt2, false, w); macArm(p, b, rq, bt2, true, w);
    A("Head", 0, 1, 0.04 + 0.06 * Math.abs(Math.sin(Math.PI * bt2)));
  }
}
/* ---------- the dance: a Macarena ----------
   One move per beat, right arm first then the left: arm out palm down, palm up, hand on the other shoulder,
   hand behind the head, hand on the other front hip, hand on the back pocket. Then three hip sways and the
   "hey!" hop with a clap and a quarter turn. The hands are placed with arm IK on points of the body, so they
   really land on the shoulder, the head and the hips of each model. Offsets are for the right arm, in the body
   frame (x to their left, y up, z forward); the left arm mirrors x. */
var MAC_B = 0.6;
var MAC_POSES = [
  /* 0 rest */      { at:"own",   off:[-0.05, -0.5, 0.06],  pole:[-0.2, 0, -1],     dir:[0, -1, 0.1],     roll:0 },
  /* 1 out down */  { at:"own",   off:[0.05, -0.05, 0.55],  pole:[-0.3, -1, 0],     dir:[0, -0.05, 1],    roll:0 },
  /* 2 out up */    { at:"own",   off:[0.05, -0.05, 0.55],  pole:[-0.3, -1, 0],     dir:[0, -0.05, 1],    roll:1 },
  /* 3 shoulder */  { at:"other", off:[-0.03, -0.03, 0.09], pole:[-0.5, -0.8, 0.3], dir:[1, 0.25, -0.35], roll:0 },
  /* 4 head */      { at:"head",  off:[-0.05, 0.08, -0.11], pole:[-1, 0.35, 0],     dir:[1, 0.15, -0.25], roll:0 },
  /* 5 front hip */ { at:"hips",  off:[0.1, 0.1, 0.16],    pole:[-0.9, -0.3, 0.3], dir:[0.6, -0.75, 0.1], roll:0 },
  /* 6 back hip */  { at:"hips",  off:[-0.13, -0.02, -0.15], pole:[-0.6, -0.2, -0.8], dir:[0.1, -1, -0.25], roll:0 },
  /* 7 clap */      { at:"chest", off:[-0.02, 0.0, 0.32],   pole:[-1, -0.5, 0],     dir:[0.55, 0.65, 0.5], roll:0 }
];
/* [beat it starts, pose] for the right arm; the left arm runs one beat later, both clap on beat 15 */
var MAC_SEQ = [[0, 1], [2, 2], [4, 3], [6, 4], [8, 5], [10, 6], [15, 7], [16.3, 0]];
var _mT = new V3(), _mT2 = new V3(), _mO = new V3(), _mP = new V3(), _mP2 = new V3(), _mD = new V3(), _mD2 = new V3(), _mH = new V3(), _mF = new V3();
function macPoseAt(beat, left){
  var lag = left ? 1 : 0, prev = 0, cur = 0, start = -9;
  for (var i = 0; i < MAC_SEQ.length; i++) {
    var st = MAC_SEQ[i][0] + (MAC_SEQ[i][1] === 7 || MAC_SEQ[i][1] === 0 ? 0 : lag);
    if (beat >= st) { prev = cur; cur = MAC_SEQ[i][1]; start = st; }
  }
  macPoseAt.o.a = prev; macPoseAt.o.b = cur; macPoseAt.o.s = clamp((beat - start) / 0.55, 0, 1);
  return macPoseAt.o;
}
macPoseAt.o = { a:0, b:0, s:1 };
function macTarget(b, rq, k, m, out, pole, dir){
  var P = MAC_POSES[k], base = P.at === "own" ? (m > 0 ? b.RightArm : b.LeftArm) : P.at === "other" ? (m > 0 ? b.LeftArm : b.RightArm) : P.at === "head" ? b.Head : P.at === "hips" ? b.Hips : b.Spine2;
  base.getWorldPosition(out);
  out.add(_mO.set(P.off[0] * m, P.off[1], P.off[2]).applyQuaternion(rq));
  pole.set(P.pole[0] * m, P.pole[1], P.pole[2]).applyQuaternion(rq);
  dir.set(P.dir[0] * m, P.dir[1], P.dir[2]).applyQuaternion(rq);
  return P.roll;
}
/* turn a bone around a world axis (the hand around its own length, for the palm up) */
function macRoll(bone, axisW, ang){
  _q.setFromAxisAngle(axisW, ang);
  bone.matrixWorld.decompose(_dp, _wq, _ds); _wq.premultiply(_q);
  bone.parent.matrixWorld.decompose(_dp, _pq, _ds);
  bone.quaternion.copy(_pq.invert().multiply(_wq));
  bone.updateMatrixWorld(true);
}
function macArm(p, b, rq, beat, left, w){
  var S = macPoseAt(beat, left), s = ease(S.s), a = S.a, c = S.b, m = left ? -1 : 1;
  var A = left ? b.LeftArm : b.RightArm, F = left ? b.LeftForeArm : b.RightForeArm, H = left ? b.LeftHand : b.RightHand, HM = left ? b.LeftHandMiddle1 : b.RightHandMiddle1;
  var r1 = macTarget(b, rq, a, m, _mT, _mP, _mD), r2 = macTarget(b, rq, c, m, _mT2, _mP2, _mD2);
  _mT.lerp(_mT2, s); _mP.lerp(_mP2, s).normalize(); _mD.lerp(_mD2, s).normalize();
  /* moving between two spots on the body the hand swings out in front, never through the chest */
  if (s > 0 && s < 1 && a !== c) _mT.add(_mO.set(0, 0, 0.14 * Math.sin(Math.PI * s)).applyQuaternion(rq));
  H.getWorldPosition(_mH); _mH.lerp(_mT, w);
  armIK(A, F, H, _mH, _mP);
  HM.getWorldPosition(_mF); H.getWorldPosition(_mH); _mF.sub(_mH).normalize();
  aimW(H, HM, _mF.lerp(_mD, w));
  /* the palm turns up: a half turn of the hand and the forearm around the arm */
  var roll = lerp(r1, r2, s) * Math.PI * w;
  if (roll > 0.001) { HM.getWorldPosition(_mF); H.getWorldPosition(_mH); macRoll(H, _mF.sub(_mH).normalize(), roll * -m); }
}
/* ---------- birthdays ----------
   On someone's birthday their desk gets a cake with candles and three balloons, and through the day each
   coworker stands up at their own desk, turns to them and waves "Happy birthday!". The greetings run on a
   world schedule (the same minutes on every screen), so everyone sees the same thing. ?bday=<id> previews it. */
var BIRTHDAYS = { luis:[12, 22] };
var BDAY_FORCE = (/[?&]bday=([a-z]+)/.exec(location.search || "") || [])[1];
var BDAY = { fired:{}, day:null };
function bdayToday(p){
  if (BDAY_FORCE) return p.id === BDAY_FORCE;
  var b = BIRTHDAYS[p.id]; if (!b) return false;
  var d = worldDate(); return d.getMonth() + 1 === b[0] && d.getDate() === b[1];
}
function bdayDeco(p){
  if (p.bdayG || !p.deskGroup) return p.bdayG;
  var g = new T.Group(), dg = p.deskGroup;
  /* the cake on a plate, white frosting with a red band, three candles */
  add(G.cyl, M("#f4f1ea", { roughness:0.4 }), 0.14, 0.012, 0.14, -0.42, 0.766, -0.6, g);
  add(G.cyl, M("#fbf6ec", { roughness:0.7 }), 0.105, 0.085, 0.105, -0.42, 0.815, -0.6, g);
  add(G.cyl, M("#e31837", { roughness:0.6 }), 0.107, 0.018, 0.107, -0.42, 0.8, -0.6, g, false);
  var flames = [];
  [[-0.035, 0], [0.035, 0], [0, 0.04]].forEach(function(c){
    add(G.cyl, M(c[1] ? "#e0b13a" : "#7fb4e8", { roughness:0.5 }), 0.006, 0.05, 0.006, -0.42 + c[0], 0.883, -0.6 + c[1] - 0.015, g, false);
    var f = add(G.sph, new T.MeshBasicMaterial({ color:0xffc04a, toneMapped:false }), 0.008, 0.014, 0.008, -0.42 + c[0], 0.92, -0.6 + c[1] - 0.015, g, false);
    flames.push(f);
  });
  /* three balloons tied to the back corner of the desk */
  var anchor = new V3(-0.78, 0.77, -0.82), balls = [];
  [["#e31837", 0, 1.62, 0.05], ["#e0b13a", -0.18, 1.78, -0.02], ["#f4f1ea", 0.14, 1.52, -0.12]].forEach(function(c, i){
    var b = add(G.sph, M(c[0], { roughness:0.25, metalness:0.05 }), 0.12, 0.145, 0.12, anchor.x + c[1], c[2], anchor.z + c[3], g);
    var knot = add(G.sph, M(c[0], { roughness:0.4 }), 0.018, 0.022, 0.018, 0, -0.15, 0, b, false); knot.scale.set(0.15, 0.15, 0.15);
    var lg = new T.BufferGeometry().setFromPoints([anchor.clone(), b.position.clone()]);
    var ln = new T.Line(lg, new T.LineBasicMaterial({ color:0x8a8a8a }));
    g.add(ln);
    balls.push({ m:b, line:ln, base:b.position.clone(), ph:i * 2.1 });
  });
  g.traverse(function(o){ o.userData.dyn = true; });
  g.userData = { flames:flames, balls:balls, anchor:anchor };
  g.visible = false;
  dg.add(g);
  p.bdayG = g;
  return g;
}
/* who greets and when: everyone with a desk, spread over the day from 9:10, a few minutes apart, in a fixed order */
function bdayPlan(b){
  var who = PEOPLE.filter(function(q){ return q !== b && !q.guest && !q.remote && q.deskGroup; });
  return who.map(function(q, i){ return { q:q, at:9 * 3600 + 600 + i * 1500 + (hkey(q.id + b.id) % 300) }; });
}
var BDAY_LINES = ["Happy birthday, {n}! 🎂", "Happy birthday! 🎉", "HBD {n}! 🥳", "Happy birthday, {n}! Cake later? 🍰"];
function bdayTick(t, dt){
  var dk = worldDateKey();
  if (BDAY.day !== dk) { BDAY.day = dk; BDAY.fired = {}; }
  PEOPLE.forEach(function(b){
    var on = bdayToday(b) && !b.guest && !b.remote;
    if (!on) { if (b.bdayG) b.bdayG.visible = false; return; }
    var g = bdayDeco(b); if (!g) return;
    g.visible = true;
    var u = g.userData;
    u.flames.forEach(function(f, i){ var s = 1 + 0.25 * Math.sin(t * 13 + i * 2) + 0.1 * Math.sin(t * 29 + i); f.scale.set(0.008 * s, 0.014 * s * 1.2, 0.008 * s); });
    u.balls.forEach(function(c){
      c.m.position.set(c.base.x + 0.03 * Math.sin(t * 0.7 + c.ph), c.base.y + 0.025 * Math.sin(t * 0.9 + c.ph * 1.3), c.base.z + 0.03 * Math.cos(t * 0.6 + c.ph));
      c.m.rotation.z = 0.08 * Math.sin(t * 0.7 + c.ph);
      var pos = c.line.geometry.attributes.position; pos.setXYZ(1, c.m.position.x, c.m.position.y - 0.17, c.m.position.z); pos.needsUpdate = true;
    });
    /* the greetings: only while the birthday person is in, each one once, a couple of seconds of slack */
    if (b.state !== "sit" || !visAt(b, t)) return;
    bdayPlan(b).forEach(function(x, i){
      var key = b.id + ":" + x.q.id;
      if (BDAY.fired[key] || t < x.at || t > x.at + 2) return;
      BDAY.fired[key] = true;
      if (!emoteStart(x.q, "wave", t)) return;
      x.q.emo.to = b;
      var line = BDAY_LINES[i % BDAY_LINES.length].replace("{n}", b.name);
      FXSAYS.push({ p:x.q, t0:t + 1.4, t1:t + 4.6, text:line });
      FXSAYS.push({ p:b, t0:t + 4.2, t1:t + 6.6, text:"Thank you, " + x.q.name + "! 😊" });
    });
  });
}
function emoteRender(p){
  var box = document.getElementById("emo"); if (!box) return;
  if (!p || p.guest || p.remote) { box.hidden = true; return; }
  box.hidden = false;
  box.innerHTML = '<p class="ask-h">Get ' + p.name + ' to</p><div class="emo-row">' + Object.keys(EMOTES).map(function(k){
    return '<button type="button" data-emo="' + k + '"><span aria-hidden="true">' + EMOTES[k].e + '</span>' + EMOTES[k].label + '</button>';
  }).join("") + '</div><p class="wnote" id="emoNote"></p>';
  box.querySelectorAll("[data-emo]").forEach(function(btn){ btn.onclick = function(){
    var note = document.getElementById("emoNote");
    if (p.emo && WT() - p.emo.t0 < p.emo.D) { note.textContent = p.name + " is still on it."; return; }
    if (!emoteStart(p, btn.dataset.emo)) { note.textContent = p.name + " is busy right now. Try again in a moment."; return; }
    note.textContent = "";
  }; });
}
function dayTint(p, key, base){
  var W = wardToday(); if (W[p.id] && W[p.id][key]) return W[p.id][key];
  var kind = /Pants|Shorts/.test(key) ? "pants" : /Suit|Coat/.test(key) ? "jacket" : /Shirt|Cloth|Top/.test(key) ? "top" : /Shoe|Sneaker/.test(key) ? "shoe" : null;
  if (!kind) return base;
  var L = dayLook(p);
  if (L.usual) return base;
  var r = dayOutfitSeed(p, key);
  /* shoes change less often than the rest */
  if (kind === "shoe" && r() < 0.5) return base;
  var pal = L.look[kind];
  return pal[Math.floor(r() * pal.length)];
}
function boneLen(p, n){
  var L = p.boneLen || (p.boneLen = {});
  if (!L[n]) { p.rig.b[n].getWorldPosition(_fa); p.rig.b[CHILD[n]].getWorldPosition(_fb); L[n] = _fa.distanceTo(_fb) || 0.3; }
  return L[n];
}
function fitSeated(p, b, n, d){
  var len = boneLen(p, n), dy;
  b[n].getWorldPosition(_fa);
  if (n === "LeftUpLeg" || n === "RightUpLeg") {
    /* thighs slope down just enough for the shins to reach the floor from the seat */
    var shin = boneLen(p, n === "LeftUpLeg" ? "LeftLeg" : "RightLeg");
    dy = clamp(ANKLE_Y + (p.toeAdj || 0) + shin * 0.96 - _fa.y, -len * 0.6, -len * 0.08);
  }
  else if (n === "LeftLeg" || n === "RightLeg") dy = clamp(ANKLE_Y + (p.toeAdj || 0) - _fa.y, -len * 0.985, -len * 0.35);
  else if (n === "LeftFoot" || n === "RightFoot") dy = clamp(TOE_Y + (p.toeAdj || 0) - _fa.y, -len * 0.7, 0);
  else dy = clamp(WRIST_Y + (p.deskGroup ? p.deskGroup.position.y : 0) - _fa.y, -len * 0.5, len * 0.6);
  var hx = d[0], hz = d[2], hl = Math.sqrt(hx * hx + hz * hz) || 1, h = Math.sqrt(Math.max(len * len - dy * dy, 0.0001));
  FIT[0] = hx / hl * h; FIT[1] = dy; FIT[2] = hz / hl * h;
  return FIT;
}
function aim(bone, child, dir, w, rq){
  if (w <= 0.001 || !bone || !child) return;
  _a.setFromMatrixPosition(bone.matrixWorld); _b.setFromMatrixPosition(child.matrixWorld);
  _d.subVectors(_b, _a).normalize();
  _t.set(dir[0], dir[1], dir[2]).normalize().applyQuaternion(rq);
  if (w < 1) _t.lerpVectors(_d, _t, w).normalize();
  _q.setFromUnitVectors(_d, _t);
  bone.matrixWorld.decompose(_dp, _wq, _ds); _wq.premultiply(_q);
  bone.parent.matrixWorld.decompose(_dp, _pq, _ds);
  bone.quaternion.copy(_pq.invert().multiply(_wq));
  bone.updateMatrixWorld(true);
}
var _dp = new V3(), _ds = new V3();
function yawBone(bone, ang){
  if (!bone || Math.abs(ang) < 0.0005) return;
  _q.setFromAxisAngle(UP, ang);
  bone.matrixWorld.decompose(_dp, _wq, _ds); _wq.premultiply(_q);
  bone.parent.matrixWorld.decompose(_dp, _pq, _ds);
  bone.quaternion.copy(_pq.invert().multiply(_wq));
  bone.updateMatrixWorld(true);
}

function colorize(mesh, p, factor){
  var g = mesh.geometry = mesh.geometry.clone();
  var pos = g.attributes.position, n = pos.count, col = new Float32Array(n * 3);
  var ofit = OUTFIT[p.id] || {};
  var cShirt = new T.Color(ofit.shirt || p.shirt), cPants = new T.Color(p.id === "olivia" ? "#3f5f8c" : (ofit.pants || p.pants)), cSkin = new T.Color(p.skin), cShoe = new T.Color(ofit.shoe || "#1b1d21"), cBelt = new T.Color("#2a2c31");
  var sleeve = p.sleeveless ? 0.14 : p.sleeves ? 0.62 : 0.32;
  for (var i = 0; i < n; i++) {
    var x = Math.abs(pos.getX(i)), y = pos.getY(i), c;
    if (y < 0.115) c = cShoe;
    else if (y > 1.48 && x < 0.2) c = cSkin;
    else if (p.vneck && pos.getZ(i) > 0.03 && y > 1.34 && x < 0.085 - (1.5 - y) * 0.5) c = cSkin;
    else if (x > sleeve && y > 1.25) c = cSkin;
    else if (y < 0.975 && x < 0.3) c = cPants;
    else if (y < 1.005 && x < 0.3) c = cBelt;
    else c = cShirt;
    col[i * 3] = c.r * factor; col[i * 3 + 1] = c.g * factor; col[i * 3 + 2] = c.b * factor;
  }
  g.setAttribute("color", new T.BufferAttribute(col, 3));
  mesh.material = new T.MeshStandardMaterial({ vertexColors:true, roughness:0.62, metalness:0, envMapIntensity:0.55 });
}

/* head attachments are modelled in the model's bind-pose space, then re-parented to the Head bone so they follow every animation */
function waveLocks(g, mats, n, o){
  var r = seeded(o.seed || 5);
  for (var i = 0; i < n; i++) {
    var ang = Math.PI * (0.42 + 1.16 * i / (n - 1)) + (r() - 0.5) * 0.1;
    var sweep = o.sweep && i > n * 0.62, pts = [];
    for (var j = 0; j <= 7; j++) {
      var k = j / 7, y = 1.745 - k * o.len, rad = 0.098 + k * 0.042;
      var w = o.amp * Math.sin(k * o.freq + i * 1.3) * Math.min(1, k * 3);
      var x = Math.sin(ang) * rad + w * Math.cos(ang), z = Math.cos(ang) * rad - 0.022 - w * Math.sin(ang);
      if (sweep) { x += k * 0.06; z += k * 0.09; }
      pts.push(new T.Vector3(x, y, z));
    }
    var geo = new T.TubeGeometry(new T.CatmullRomCurve3(pts), 18, o.thick * (0.85 + r() * 0.3), 6, false);
    var m = new T.Mesh(geo, mats[i % mats.length]);
    m.castShadow = false; g.add(m);
  }
}
function buildHead(p, model, head){
  var g = new T.Group(); model.add(g);
  var hm = new T.MeshStandardMaterial({ color:p.hair, roughness:0.48, envMapIntensity:0.55 });
  var cap = add(G.hcap2, hm, 0.097, 0.114, 0.137, 0, 1.709, -0.008, g);
  cap.rotation.x = -0.42;
  var st = p.style;
  if (st === "curly" || st === "softwave" || st === "straight") {
    /* smooth, flowing locks: tube strands along wavy paths around the back and sides */
    var hl = new T.MeshStandardMaterial({ color:p.highlight || p.hair, roughness:0.45, envMapIntensity:0.55 });
    var part = p.part || 0;
    add(G.hsph, hm, 0.112, 0.108, 0.13, part * 0.3, 1.69, -0.028, g);
    add(G.hsph, hm, 0.106, 0.072, 0.13, part * 0.6, 1.752, -0.004, g);
    if (st === "curly") waveLocks(g, [hm, hl, hm], 20, { len:0.44, amp:0.024, freq:10, thick:0.024, sweep:true, seed:42 });
    else if (st === "softwave") waveLocks(g, [hm, hm, hl], 16, { len:0.32, amp:0.011, freq:5, thick:0.021, sweep:false, seed:17 });
    else waveLocks(g, [hm, hm, hl], 17, { len:0.4, amp:0.0035, freq:2, thick:0.021, sweep:false, seed:23 });
    if (p.framing) [-1, 1].forEach(function(s){
      var fp = [new T.Vector3(s * 0.086, 1.74, 0.07), new T.Vector3(s * 0.098, 1.66, 0.075), new T.Vector3(s * 0.1, 1.56, 0.06), new T.Vector3(s * 0.11, 1.46, 0.045)];
      var fm = new T.Mesh(new T.TubeGeometry(new T.CatmullRomCurve3(fp), 24, 0.012, 8, false), hm); g.add(fm);
    });
  } else if (st === "short") {
    add(G.hsph, hm, 0.1, 0.064, 0.127, 0, 1.758, 0.004, g);
  } else {
    add(G.hsph, hm, 0.104, 0.1, 0.124, 0, 1.68, -0.03, g);
    add(G.hsph, hm, 0.102, 0.066, 0.128, 0, 1.756, 0.0, g);
    if (st === "pony") {
      var pony = add(G.hsph, hm, 0.042, 0.17, 0.046, 0, 1.6, -0.155, g);
      pony.rotation.x = 0.3;
      add(G.cyl, M("#E31837", { roughness:0.5 }), 0.03, 0.024, 0.03, 0, 1.705, -0.136, g, false).rotation.x = 1.1;
    } else {
      var back = add(G.hsph, hm, 0.1, 0.215, 0.06, 0, 1.55, -0.09, g);
      back.rotation.x = 0.12;
      [-1, 1].forEach(function(s){ add(G.hsph, hm, 0.028, 0.13, 0.05, s * 0.088, 1.6, 0.005, g); });
      if (st === "wavy") {
        waveLocks(g, [hm], 10, { len:0.3, amp:0.012, freq:6, thick:0.018, sweep:false, seed:9 });
      } else if (st === "halfup") {
        add(G.hsph, hm, 0.042, 0.04, 0.042, 0, 1.745, -0.128, g);
      }
    }
  }
  if (p.headphones) {
    var hpDark = M("#1b1e23", { roughness:0.35, metalness:0.3 }), hpRed = M("#E31837", { roughness:0.35 });
    add(G.band3, hpDark, 1, 1.02, 1.3, 0, 1.69, 0.004, g);
    [-1, 1].forEach(function(s){
      add(G.cyl, hpDark, 0.046, 0.036, 0.046, s * 0.1, 1.675, 0.004, g).rotation.z = Math.PI / 2;
      add(G.cyl, hpRed, 0.036, 0.012, 0.036, s * 0.122, 1.675, 0.004, g, false).rotation.z = Math.PI / 2;
    });
  }
  if (p.glasses) {
    var fr = M("#0e0f11", { roughness:0.32, metalness:0.2 });
    var lens = new T.MeshStandardMaterial({ color:0x2a3138, roughness:0.08, metalness:0.1, transparent:true, opacity:0.22, depthWrite:false });
    [-1, 1].forEach(function(s){
      var cx = s * 0.034, cy = 1.668, cz = 0.133;
      add(G.box, fr, 0.05, 0.006, 0.006, cx, cy + 0.016, cz, g, false);
      add(G.box, fr, 0.05, 0.005, 0.006, cx, cy - 0.016, cz, g, false);
      add(G.box, fr, 0.005, 0.034, 0.006, cx - 0.025, cy, cz, g, false);
      add(G.box, fr, 0.005, 0.034, 0.006, cx + 0.025, cy, cz, g, false);
      var l = new T.Mesh(G.plane, lens); l.scale.set(0.046, 0.028, 1); l.position.set(cx, cy, cz - 0.001); g.add(l);
      add(G.box, fr, 0.005, 0.005, 0.13, s * 0.06, cy + 0.012, cz - 0.065, g, false);
    });
    add(G.box, fr, 0.018, 0.004, 0.005, 0, 1.676, 0.133, g, false);
  }
  /* face: eyes with pupils (they blink), brows, a nose hint and a mouth that opens while talking */
  var sclera = M("#f3f0ea", { roughness:0.35, polygonOffset:true, polygonOffsetFactor:-2, polygonOffsetUnits:-2 }), pupilM = M(p.eyeColor || "#1c1e23", { roughness:0.2, polygonOffset:true, polygonOffsetFactor:-4, polygonOffsetUnits:-4 });
  var browM = M(new T.Color(p.hair).multiplyScalar(0.8).getStyle(), { roughness:0.6 });
  var eyes = [], brows = [], cheeks = [];
  var skinM = M(p.skin, { roughness:0.55 });
  [-1, 1].forEach(function(s){
    var eg = new T.Group(); eg.position.set(s * 0.031, 1.668, 0.116); g.add(eg);
    add(G.hsph, sclera, 0.016, p.eyeShape === "almond" ? 0.0098 : 0.0125, 0.0035, 0, 0, 0, eg, false);
    if (p.eyeShape === "almond") eg.rotation.z = s * 0.1;
    add(G.hsph, pupilM, 0.0074, 0.008, 0.0016, 0, 0, 0.0031, eg, false);
    eyes.push(eg);
    var br = add(G.box, browM, 0.024, p.eyeShape === "almond" ? 0.0026 : 0.0034, 0.003, s * 0.033, 1.69, 0.118, g, false);
    br.rotation.z = -s * 0.1; br.userData.s = s; brows.push(br);
  });
  add(G.hsph, skinM, 0.0068, 0.013, 0.0065, 0, 1.646, 0.125, g, false);
  var mouth = add(G.hsph, M(p.lips || "#7b3f3b", { roughness:0.4, polygonOffset:true, polygonOffsetFactor:-3, polygonOffsetUnits:-3 }), 0.016, 0.0034, 0.003, 0, 1.617, 0.12, g, false);
  mouth.userData.base = 0.0034;
  /* mouth curve for expressions: a thin arc, upturned for a smile, turned down for a frown */
  var lipM = M(p.lips || "#7b3f3b", { roughness:0.4, polygonOffset:true, polygonOffsetFactor:-3, polygonOffsetUnits:-3 });
  if (p.earrings) {
    var gold = M("#d4a640", { roughness:0.22, metalness:1 });
    [-1, 1].forEach(function(s){
      if (p.earrings === "drop") { add(G.cyl, gold, 0.0018, 0.012, 0.0018, s * 0.093, 1.6, -0.004, g, false); add(G.box, gold, 0.004, 0.012, 0.004, s * 0.093, 1.588, -0.004, g, false); }
      else { var hs = p.earrings === "small" ? 0.55 : 1; var hoop = add(G.hoop, gold, hs, hs, hs, s * 0.094, 1.6 + (1 - hs) * 0.008, -0.005, g, false); hoop.rotation.y = Math.PI / 2; }
    });
  }
  costume(p, g);
  if (p.sunglasses && !(SZ && SZ.costume[p.id])) {
    /* sunglasses resting on top of the head */
    var sgF = M("#1a1b1e", { roughness:0.3, metalness:0.3 }), sgL = M("#2c2a2a", { roughness:0.08, metalness:0.4 });
    var sgg = new T.Group(); sgg.position.set(0, 1.836, 0.03); sgg.rotation.x = -0.32; g.add(sgg);
    [-1, 1].forEach(function(s){ add(G.box, sgL, 0.046, 0.026, 0.004, s * 0.034, 0, 0, sgg, false); add(G.box, sgF, 0.05, 0.003, 0.005, s * 0.034, 0.014, 0, sgg, false); });
    add(G.box, sgF, 0.02, 0.003, 0.004, 0, 0.01, 0, sgg, false);
  }
  var curve = new T.Mesh(G.mouthArc, lipM);
  curve.position.set(0, 1.62, 0.121); g.add(curve);
  p.face = { eyes:eyes, mouth:mouth, curve:curve, brows:brows, cheeks:cheeks };
  mergeStatic(g, [eyes[0], eyes[1], mouth, curve].concat(brows));
  model.updateMatrixWorld(true);
  head.attach(g);
}
function mergeStatic(g, keep){
  var groups = {}, victims = [];
  g.children.forEach(function(o){
    if (!o.isMesh || keep.indexOf(o) >= 0 || Array.isArray(o.material) || !o.geometry.index) return;
    var at = o.geometry.attributes;
    if (!at.position || !at.normal || !at.uv || Object.keys(at).length !== 3) return;
    o.updateMatrix();
    (groups[o.material.uuid] = groups[o.material.uuid] || { mat:o.material, cast:o.castShadow, geos:[] }).geos.push(o.geometry.clone().applyMatrix4(o.matrix));
    victims.push(o);
  });
  victims.forEach(function(o){ g.remove(o); });
  Object.keys(groups).forEach(function(k){
    var gr = groups[k], geo = gr.geos.length > 1 ? BufferGeometryUtils.mergeGeometries(gr.geos, false) : gr.geos[0];
    if (!geo) return;
    var m = new T.Mesh(geo, gr.mat); m.castShadow = gr.cast; m.receiveShadow = true; g.add(m);
  });
}
function buildProps(p, model, hand){
  var g = new T.Group(); model.add(g);
  var mugMat = p.id === "debbie" ? new T.MeshPhysicalMaterial({ color:0xdfeff7, roughness:0.05, transmission:0.85, thickness:0.02, transparent:true, opacity:0.6 }) : M(p.id === "olivia" ? "#b9d3bd" : "#ffffff", { roughness:0.4 });
  p.mug = add(G.cyl, mugMat, 0.034, 0.08, 0.034, -0.79, 1.43, 0.03, g, false);
  p.phone = add(G.box, M("#16181c", { roughness:0.3, metalness:0.4 }), 0.1, 0.006, 0.05, -0.8, 1.415, -0.03, g, false);
  if (p.id === "olivia") p.swatch = add(G.box, M("#2fb3a3", { roughness:0.6 }), 0.16, 0.004, 0.2, -0.82, 1.412, 0.0, g, false);
  if (p.id === "carla") p.swatch = add(G.box, M("#f4f1ea", { roughness:0.7 }), 0.17, 0.006, 0.23, -0.82, 1.412, 0.0, g, false);
  [p.mug, p.phone, p.swatch].forEach(function(m){ if (m) m.visible = false; });
  model.updateMatrixWorld(true);
  hand.attach(g);
}

/* ---------- clothing: garment shells cut from the body mesh, offset outward and skinned to the same skeleton ---------- */
function fabricNormal(twill){
  var N = 128, c = document.createElement("canvas"); c.width = c.height = N;
  var g = c.getContext("2d"), img = g.createImageData(N, N), h = new Float32Array(N * N), r = seeded(twill ? 7 : 3), x, y;
  for (y = 0; y < N; y++) for (x = 0; x < N; x++) {
    var v = twill ? 0.5 + 0.5 * Math.sin((x + y) * Math.PI / 3) : (0.5 + 0.5 * Math.sin(x * Math.PI / 2)) * (Math.floor(y / 2) % 2 ? 1 : 0.55) + (0.5 + 0.5 * Math.sin(y * Math.PI / 2)) * (Math.floor(x / 2) % 2 ? 0.55 : 1);
    h[y * N + x] = v + (r() - 0.5) * 0.25;
  }
  for (y = 0; y < N; y++) for (x = 0; x < N; x++) {
    var dx = h[y * N + (x + 1) % N] - h[y * N + (x + N - 1) % N], dy = h[((y + 1) % N) * N + x] - h[((y + N - 1) % N) * N + x];
    var nx = -dx * 1.4, ny = -dy * 1.4, nz = 1, l = Math.hypot(nx, ny, nz), i = (y * N + x) * 4;
    img.data[i] = (nx / l * 0.5 + 0.5) * 255; img.data[i + 1] = (ny / l * 0.5 + 0.5) * 255; img.data[i + 2] = (nz / l * 0.5 + 0.5) * 255; img.data[i + 3] = 255;
  }
  g.putImageData(img, 0, 0);
  var t = new T.CanvasTexture(c);
  t.wrapS = t.wrapT = T.RepeatWrapping; t.repeat.set(14, 14); t.anisotropy = 4;
  return t;
}
var WEAVE = null, TWILL = null;

var GARMENTS = ["shirt", "pants", "shoe", "belt", "trim"];
var THICK = { shirt:0.022, pants:0.017, shoe:0.016, belt:0.027, trim:0.03 };
function thickAt(gk, x, y, p){
  x = Math.abs(x);
  if (gk === "shirt") {
    /* puffed sleeves: one smooth gathered bulge over the upper arm that eases back down into the cuff */
    var puff = p && p.puff && y > 1.25 ? 0.026 * ease((x - 0.18) / 0.06) * (1 - ease((x - 0.28) / 0.055)) : 0;
    /* the shoulder top folds when the arm comes down from the bind pose: a thinner shell there keeps the fold from flaring into flaps */
    var fold = y > 1.36 ? bump(x, 0.13, 0.25, 0.04) * ease((y - 1.36) / 0.06) : 0;
    if (p && p.coat) return 0.02 * (1 - 0.6 * fold) - 0.009 * bump(y, 1.0, 1.15, 0.04) + (y < 0.92 ? (0.92 - y) * 0.035 : 0);
    return 0.022 * (1 - 0.6 * fold) + puff + (y < 1.1 ? (1.1 - y) * 0.16 : 0);
  }
  if (gk === "pants") return 0.017 + (y < 0.35 ? (0.35 - y) * 0.045 : 0);
  if (gk === "belt" && p && p.coat) return 0.028;
  if (gk === "trim") return y > 1.44 ? 0.026 : 0.027;
  return THICK[gk];
}
function denimTex(){
  return canvasTex(256, 256, function(g, w, h){
    var r = seeded(55), i;
    g.fillStyle = "#3f5f8c"; g.fillRect(0, 0, w, h);
    for (i = -h; i < w; i += 3) { g.strokeStyle = i % 6 ? "rgba(20,32,58,0.35)" : "rgba(170,190,220,0.18)"; g.lineWidth = 1.2; g.beginPath(); g.moveTo(i, 0); g.lineTo(i + h, h); g.stroke(); }
    for (i = 0; i < 40; i++) { var gr = g.createRadialGradient(r() * w, r() * h, 1, r() * w, r() * h, 20 + r() * 40); gr.addColorStop(0, "rgba(190,210,235,0.16)"); gr.addColorStop(1, "rgba(190,210,235,0)"); g.fillStyle = gr; g.fillRect(0, 0, w, h); }
    for (i = 0; i < 1600; i++) { g.fillStyle = "rgba(255,255,255," + (r() * 0.06).toFixed(3) + ")"; g.fillRect(r() * w, r() * h, 1, 2); }
  });
}
var DENIM = null;
var OUTFIT = {
  luis:      { shirt:"#3b6ea8", pants:"#26292f", shoe:"#4a2d1a", trim:"#2c5688" },
  erica:     { shirt:"#4a4d52", pants:"#1d1f24", shoe:"#141518", trim:"#43464b" },
  allyson:   { shirt:"#7a4d9e", pants:"#2c2a33", shoe:"#5a2830", trim:"#5f3c80" },
  stephanie: { shirt:"#141416", pants:"#1c2333", shoe:"#141518", trim:"#141416" },
  debbie:    { shirt:"#2a2b30", pants:"#17181b", shoe:"#141518", trim:"#1b1c20" },
  olivia:    { shirt:"#bfa37a", pants:"#4a4f58", shoe:"#ecebe6", trim:"#9c7f55", belt:"#7d6140" },
  carla:     { shirt:"#e2ac2f", pants:"#1f2c4a", shoe:"#6b4226", trim:"#c58f1f" },
  marissa:   { shirt:"#4f7cc4", pants:"#2a2d35", shoe:"#141518", trim:"#3c64a5" },
  stephanieb:{ shirt:"#151618", pants:"#2b2f36", shoe:"#141518", trim:"#151618" }
};
/* a costume that is a whole outfit swaps the clothes colours for the season */
if (SZ) Object.keys(SZ.costume).forEach(function(id){ var c = COSTUME_OUTFIT[SZ.costume[id]]; if (c) OUTFIT[id] = c; });
function garmentOf(p, x, y, zz){
  x = Math.abs(x);
  if (y < 0.12) return "shoe";
  if (y > 1.505 && x < 0.2) return null;
  if (y > 1.2 && x > sleeveX(p)) return null;
  if (p.vneck && zz > 0.04 && y > 1.36 && x < 0.075 - (1.5 - y) * 0.5) return null;
  if (x < 0.3 && y < waistY(p)) return "pants";
  return "shirt";
}
function sleeveX(p){ return p.sleeveless ? 0.17 : p.sleeves ? 0.665 : 0.36; }
/* where the top ends and the trousers start: the shirt is tucked at the waist, a coat runs down to the knee */
function waistY(p){ return p.coat ? 0.6 : 1.008; }
function triGarments(reg, idx){
  var out = new Array(idx.length / 3);
  for (var k = 0; k < idx.length; k += 3) {
    var a = reg[idx[k]], b = reg[idx[k + 1]], c = reg[idx[k + 2]];
    out[k / 3] = a && b && c ? (a === b || a === c ? a : b === c ? b : a) : null;
  }
  return out;
}
/* trim (collar, cuffs, waistband) is painted on the shirt shell as a soft vertex colour instead of a separate
   material: following triangle edges it showed as a jagged staircase, sampled as a smooth field it reads as a clean edge */
function trimWeight(p, x, y, zz){
  x = Math.abs(x);
  var w = 0;
  if (!p.coat && x < 0.3) w = Math.max(w, 1 - ease((y - 1.03) / 0.014));
  if (!p.sleeves && !p.sleeveless && y > 1.2) w = Math.max(w, ease((x - 0.3) / 0.03));
  if (p.sleeves && y > 1.2) w = Math.max(w, ease((x - 0.6) / 0.03));
  w = Math.max(w, ease((y - 1.442) / 0.02) * (1 - ease((x - 0.096) / 0.02)));
  /* trench: a wider collar and a turned-up hem band */
  if (p.coat) w = Math.max(w, ease((y - 1.4) / 0.03) * (1 - ease((x - 0.13) / 0.025)), 1 - ease((y - 0.635) / 0.02));
  return w;
}
/* Garment shells. Every edge of a garment is a straight line, never a staircase of triangle edges:
   - a triangle that crosses from one garment into the one below goes into both; in the upper one its lower corners are
     lifted onto the boundary level, the lower one simply continues underneath;
   - at the cuffs and the neckline the bare-skin corners are pulled onto the cuff or neck line, the body shows beyond it;
   - the belt is a separate band laid over the waist, its corners clamped between two level lines. */
var LAYER = { shoe:0, pants:1, shirt:2 };
function buildClothes(p, body){
  if (!WEAVE) { WEAVE = fabricNormal(false); TWILL = fabricNormal(true); }
  var g = body.geometry, pos = g.attributes.position, nor = g.attributes.normal, uv = g.attributes.uv;
  var si = g.attributes.skinIndex, sw = g.attributes.skinWeight, idx = g.index.array, n = pos.count, i, k;
  var reg = new Array(n);
  for (i = 0; i < n; i++) reg[i] = garmentOf(p, pos.getX(i), pos.getY(i), pos.getZ(i));
  var surfN = body.userData.surfN || n, SX = sleeveX(p), WY = waistY(p);
  var P = [], N = [], U = [], SI = [], SW = [], C = [], IDX = [], groups = [];
  var o = OUTFIT[p.id] || { shirt:p.shirt, pants:p.pants, shoe:"#141518", trim:p.shirt };
  var cS = new T.Color(o.shirt), cT = new T.Color(o.trim), cV = new T.Color();
  var lowY = { shoe:-1, pants:0.12, shirt:WY };
  var BELT = p.coat ? [0.985, 1.035] : [0.975, 1.008];
  /* The body has no skin between the pelvis and the chest, only the ball joints of the spine, and those get no shell:
     the top showed a hole all round the waist. A band lofted from the pelvis rim up to the chest rim closes it.
     Both rims curl inwards, so offset along their normals the shells rose into teeth there: near a rim the shells are
     cut on the smoothed rim line (L below, H above, per slice of the waist) and pushed out level, and the band runs
     from just under L to just over H */
  var NB = 48, WB = { lo:[], hi:[], L:[], H:[], cz:0 }, b, zl = 1, zh = -1, edges = new Map();
  for (i = 0; i < surfN; i++) if (Math.abs(pos.getX(i)) < 0.3 && pos.getY(i) > 1 && pos.getY(i) < 1.3) { zl = Math.min(zl, pos.getZ(i)); zh = Math.max(zh, pos.getZ(i)); }
  WB.cz = (zl + zh) / 2;
  function sliceOf(x, z){ return Math.floor((Math.atan2(x, z - WB.cz) / (2 * Math.PI) + 1) * NB) % NB; }
  for (k = 0; k < idx.length; k += 3) {
    if (idx[k] >= surfN || idx[k + 1] >= surfN || idx[k + 2] >= surfN) continue;
    for (var e0 = 0; e0 < 3; e0++) { var ea = idx[k + e0], eb = idx[k + (e0 + 1) % 3], ek = Math.min(ea, eb) * n + Math.max(ea, eb); edges.set(ek, (edges.get(ek) || 0) + 1); }
  }
  /* the rims are the open edges: per slice the highest open vertex of the pelvis and the lowest of the chest */
  edges.forEach(function(cnt, ek){
    if (cnt !== 1) return;
    [Math.floor(ek / n), ek % n].forEach(function(v){
      var x = pos.getX(v), y = pos.getY(v);
      if (Math.abs(x) > 0.3 || y < 0.95 || y > 1.35) return;
      var s = sliceOf(x, pos.getZ(v));
      if (y < 1.15) { if (WB.lo[s] === undefined || y > pos.getY(WB.lo[s])) WB.lo[s] = v; }
      else if (WB.hi[s] === undefined || y < pos.getY(WB.hi[s])) WB.hi[s] = v;
    });
  });
  /* a slice the rim happens to skip borrows the nearest one */
  var WOK = WB.lo.some(function(v){ return v !== undefined; }) && WB.hi.some(function(v){ return v !== undefined; });
  if (WOK) [WB.lo, WB.hi].forEach(function(arr){
    var src = arr.slice();
    for (b = 0; b < NB; b++) for (var d = 0; arr[b] === undefined; d++)
      [b + d, b - d].some(function(j){ j = (j + NB) % NB; if (src[j] === undefined) return false; arr[b] = src[j]; return true; });
  });
  if (WOK) for (b = 0; b < NB; b++) {
    var sl = 0, sh = 0;
    for (k = -2; k <= 2; k++) { sl += pos.getY(WB.lo[(b + k + NB) % NB]); sh += pos.getY(WB.hi[(b + k + NB) % NB]); }
    WB.L[b] = sl / 5; WB.H[b] = sh / 5;
  }
  /* the cut height for a vertex near a rim, or null */
  function waistCut(v, y){
    if (!WOK || v >= surfN || y < 0.95 || y > 1.35 || Math.abs(pos.getX(v)) > 0.3) return null;
    var s = sliceOf(pos.getX(v), pos.getZ(v));
    if (y < 1.15) return y > WB.L[s] - 0.02 ? Math.min(y, WB.L[s]) : null;
    return y < WB.H[s] + 0.02 ? Math.max(y, WB.H[s]) : null;
  }
  function vert(map, v, gk, px, py, th){
    var cut = waistCut(v, py), key = v * 4 + (cut === null && py === pos.getY(v) && px === pos.getX(v) ? 0 : 1), ni = map.get(key);
    if (ni !== undefined) return ni;
    ni = P.length / 3; map.set(key, ni);
    var nx = nor.getX(v), ny = nor.getY(v), nz = nor.getZ(v);
    if (cut !== null) { nx = px; nz = pos.getZ(v) - WB.cz; var nl = Math.hypot(nx, nz) || 1; nx /= nl; nz /= nl; ny = 0; py = cut; }
    P.push(px + nx * th, py + ny * th, pos.getZ(v) + nz * th);
    N.push(nx, ny, nz); U.push(uv ? uv.getX(v) : 0, uv ? uv.getY(v) : 0);
    SI.push(si.getX(v), si.getY(v), si.getZ(v), si.getW(v)); SW.push(sw.getX(v), sw.getY(v), sw.getZ(v), sw.getW(v));
    cV.copy(cS).lerp(cT, gk === "shirt" ? trimWeight(p, px, py, pos.getZ(v)) : 0);
    C.push(cV.r, cV.g, cV.b);
    return ni;
  }
  /* each column of the band joins the pelvis edge to the chest edge of its slice and is skinned as a blend of the two,
     so it bends with the spine when walking or seated; the weave is mapped at the body's own uv density */
  function waistBand(){
    if (!WOK) return;
    var ROWS = 8, base = P.length / 3, c, r;
    for (b = 0; b < NB; b++) {
      var a = WB.lo[b], h = WB.hi[b], ya = pos.getY(a), dy = pos.getY(h) - ya, ang = (b + 0.5) / NB * 2 * Math.PI;
      for (r = 0; r <= ROWS; r++) {
        var y = lerp(WB.L[b] - 0.012, WB.H[b] + 0.012, r / ROWS), t = (y - ya) / dy;
        var x = lerp(pos.getX(a), pos.getX(h), t), z = lerp(pos.getZ(a), pos.getZ(h), t);
        var nx = Math.sin(ang), nz = Math.cos(ang), rad = Math.hypot(x, z - WB.cz), th = thickAt("shirt", x, y, p) - 0.003;
        P.push(nx * (rad + th), y, WB.cz + nz * (rad + th)); N.push(nx, 0, nz);
        U.push(ang * 0.12 * 0.87, y * 0.87);
        cV.copy(cS).lerp(cT, trimWeight(p, nx * rad, y, WB.cz + nz * rad)); C.push(cV.r, cV.g, cV.b);
        var w = {}, s = clamp(t, 0, 1);
        [[a, 1 - s], [h, s]].forEach(function(qq){
          var js = [si.getX(qq[0]), si.getY(qq[0]), si.getZ(qq[0]), si.getW(qq[0])], ws = [sw.getX(qq[0]), sw.getY(qq[0]), sw.getZ(qq[0]), sw.getW(qq[0])];
          for (c = 0; c < 4; c++) if (ws[c]) w[js[c]] = (w[js[c]] || 0) + ws[c] * qq[1];
        });
        var ks = Object.keys(w).sort(function(m1, m2){ return w[m2] - w[m1]; }).slice(0, 4), tot = 0;
        ks.forEach(function(j){ tot += w[j]; });
        for (c = 0; c < 4; c++) { SI.push(ks[c] ? +ks[c] : 0); SW.push(ks[c] ? w[ks[c]] / tot : 0); }
      }
    }
    for (b = 0; b < NB; b++) {
      var c0 = base + b * (ROWS + 1), c1 = base + ((b + 1) % NB) * (ROWS + 1);
      for (r = 0; r < ROWS; r++) IDX.push(c0 + r, c1 + r, c1 + r + 1, c0 + r, c1 + r + 1, c0 + r + 1);
    }
  }
  ["shirt", "pants", "shoe", "belt"].forEach(function(gk){
    var gi = GARMENTS.indexOf(gk), map = new Map(), start = IDX.length;
    for (k = 0; k < idx.length; k += 3) {
      var tri = [idx[k], idx[k + 1], idx[k + 2]];
      /* the joint rings under the surface get no shell of their own: offset along their own normals they poked out as tufts */
      if (tri[0] >= surfN || tri[1] >= surfN || tri[2] >= surfN) continue;
      var ra = reg[tri[0]], rb = reg[tri[1]], rc = reg[tri[2]], out = [], e, v, x, y, ax;
      if (gk === "belt") {
        if (p.coat || !ra || !rb || !rc) continue;
        var y0 = Math.min(pos.getY(tri[0]), pos.getY(tri[1]), pos.getY(tri[2])), y1 = Math.max(pos.getY(tri[0]), pos.getY(tri[1]), pos.getY(tri[2]));
        if (y1 <= BELT[0] || y0 >= BELT[1] || Math.abs(pos.getX(tri[0])) > 0.3) continue;
        for (e = 0; e < 3; e++) { v = tri[e]; y = clamp(pos.getY(v), BELT[0], BELT[1]); out.push(vert(map, v, gk, pos.getX(v), y, thickAt("belt", pos.getX(v), y, p))); }
        IDX.push(out[0], out[1], out[2]);
        continue;
      }
      if (ra !== gk && rb !== gk && rc !== gk) continue;
      var bare = !ra || !rb || !rc;
      for (e = 0; e < 3 && out; e++) {
        v = tri[e]; x = pos.getX(v); y = pos.getY(v); ax = Math.abs(x);
        var r = reg[v];
        if (r === gk || (r && LAYER[r] > LAYER[gk])) out.push(vert(map, v, gk, x, y, thickAt(gk, x, y, p)));
        else if (r) { y = Math.max(y, lowY[gk]); out.push(vert(map, v, gk, x, y, thickAt(gk, x, y, p))); }
        else if (gk === "shirt" && y > 1.2 && ax > SX) { x = Math.sign(x) * SX; out.push(vert(map, v, gk, x, y, thickAt(gk, x, y, p))); }
        else if (gk === "shirt" && y > 1.505 && ax < 0.2) { y = 1.505; out.push(vert(map, v, gk, x, y, thickAt(gk, x, y, p))); }
        else out = null;
      }
      if (out && !(bare && gk !== "shirt")) IDX.push(out[0], out[1], out[2]);
    }
    if (gk === "shirt") waistBand();
    if (IDX.length > start) groups.push([start, IDX.length - start, gi]);
  });
  var geo = new T.BufferGeometry();
  geo.setAttribute("position", new T.Float32BufferAttribute(P, 3));
  geo.setAttribute("normal", new T.Float32BufferAttribute(N, 3));
  geo.setAttribute("uv", new T.Float32BufferAttribute(U, 2));
  geo.setAttribute("skinIndex", new T.Uint16BufferAttribute(SI, 4));
  geo.setAttribute("skinWeight", new T.Float32BufferAttribute(SW, 4));
  geo.setAttribute("color", new T.Float32BufferAttribute(C, 3));
  geo.setIndex(IDX);
  groups.forEach(function(gr){ geo.addGroup(gr[0], gr[1], gr[2]); });
  var shirtM = new T.MeshStandardMaterial({ color:0xffffff, vertexColors:true, roughness:0.86, normalMap:WEAVE, normalScale:new T.Vector2(0.6, 0.6), envMapIntensity:0.5 });
  var mats = [
    shirtM,
    p.id === "olivia"
      ? new T.MeshStandardMaterial({ color:0xffffff, map:(DENIM = DENIM || denimTex()), roughness:0.88, normalMap:TWILL, normalScale:new T.Vector2(0.7, 0.7), envMapIntensity:0.45 })
      : new T.MeshStandardMaterial({ color:o.pants, roughness:0.8, normalMap:TWILL, normalScale:new T.Vector2(0.55, 0.55), envMapIntensity:0.5 }),
    new T.MeshStandardMaterial({ color:o.shoe, roughness:0.3, metalness:0.05, envMapIntensity:0.8 }),
    o.belt ? new T.MeshStandardMaterial({ color:o.belt, roughness:0.75, normalMap:TWILL, normalScale:new T.Vector2(0.5, 0.5), envMapIntensity:0.5 }) : M("#2a2c31", { roughness:0.4, envMapIntensity:0.6 }),
    new T.MeshStandardMaterial({ color:o.trim, roughness:0.8, normalMap:WEAVE, normalScale:new T.Vector2(0.4, 0.4), envMapIntensity:0.5 })
  ];
  var cl = new T.SkinnedMesh(geo, mats);
  cl.bind(body.skeleton, body.bindMatrix);
  cl.frustumCulled = false; cl.castShadow = false; cl.receiveShadow = true;
  body.parent.add(cl);
  return cl;
}
/* trench belt: a rigid band fitted to the waist and carried by the hips, with a buckle at the front */
function trenchBelt(p, model, body){
  var pos = body.geometry.attributes.position, n = body.userData.surfN || pos.count, Y = 1.075;
  var x1 = 0, z0 = 1, z1 = -1;
  for (var i = 0; i < n; i++) {
    if (Math.abs(pos.getY(i) - Y) > 0.012 || Math.abs(pos.getX(i)) > 0.3) continue;
    x1 = Math.max(x1, Math.abs(pos.getX(i))); z0 = Math.min(z0, pos.getZ(i)); z1 = Math.max(z1, pos.getZ(i));
  }
  if (!x1 || z1 <= z0) return;
  var o = OUTFIT[p.id], m = new T.MeshStandardMaterial({ color:o.belt || o.trim, roughness:0.7, normalMap:TWILL, normalScale:new T.Vector2(0.5, 0.5), envMapIntensity:0.5 });
  var g = new T.Group(); model.add(g);
  var pad = 0.022, cz = (z0 + z1) / 2;
  var band = new T.Mesh(new T.CylinderGeometry(1, 1, 0.042, 40, 1, true), m);
  band.scale.set(x1 + pad, 1, (z1 - z0) / 2 + pad); band.position.set(0, Y, cz); g.add(band);
  var buckle = M("#6d5434", { roughness:0.45, metalness:0.4 });
  add(G.box, buckle, 0.05, 0.05, 0.012, 0, Y, z1 + pad + 0.004, g, false);
  add(G.box, m, 0.03, 0.03, 0.014, 0, Y, z1 + pad + 0.008, g, false);
  model.updateMatrixWorld(true);
  model.getObjectByName("mixamorigHips").attach(g);
}
/* body triangles that sit entirely under a garment are never seen: removing them ends any z-fighting with the shells */
function hideCovered(p, body){
  var g = body.geometry, pos = g.attributes.position, idx = g.index.array, keep = [];
  var reg = new Array(pos.count);
  for (var i = 0; i < pos.count; i++) reg[i] = garmentOf(p, pos.getX(i), pos.getY(i), pos.getZ(i));
  var triG = triGarments(reg, idx);
  for (var k = 0; k < idx.length; k += 3) {
    if (triG[k / 3] && triG[k / 3] !== "shoe") continue;
    keep.push(idx[k], idx[k + 1], idx[k + 2]);
  }
  g.setIndex(keep);
}
var GLTF = null, CLIPS = {};
function makeRig(p, sc){
  var root = new T.Group();
  root.rotation.order = "YXZ";
  var real = p.model && REAL[p.model];
  /* characters modelled on heels stand that much taller: with flat shoes swapped in, lower them to the floor */
  p.footDrop = real ? (REAL_MODELS[p.model].footDrop || 0) : 0;
  p.footScale = real ? (REAL_MODELS[p.model].footScale || 0) : 0;
  var model = SkeletonUtils.clone(real ? real.scene : GLTF.scene);
  p.k = p.id === "debbie" || p.id === "olivia" ? 0.945 : 1;
  model.scale.setScalar(real ? real.scale : CH_SCALE * p.k);
  /* Olivia is slim: a narrower frame under the tailored trench */
  if (p.slim) { model.scale.x *= p.slim; model.scale.z *= p.slim; }
  p.seatDrop = 1.04 * CH_SCALE * p.k - 0.53;
  root.add(model);
  var bodyMesh = null;
  model.traverse(function(o){
    if (o.isSkinnedMesh && real) {
      if (/Eyelash|Eyeleash|Eyelasshes/i.test(o.name)) { o.visible = false; return; }
      o.castShadow = /Body|Shirt|Suit|Coat|Cloth|Pants|Shorts/.test(o.name); o.receiveShadow = false; o.frustumCulled = false;
      if (REAL_MODELS[p.model].ownHair && /Hair/.test(o.name)) { o.visible = false; return; }
      var tint = REAL_MODELS[p.model].tint || {}, key = Object.keys(tint).find(function(k){ return o.name.indexOf(k) >= 0; });
      if (key) { o.material = o.material.clone(); wardMat(o, p, key, tint[key]); }
      return;
    }
    if (o.isSkinnedMesh) {
      colorize(o, p, 1);
      o.castShadow = o.name.indexOf("Joints") < 0; o.receiveShadow = true; o.frustumCulled = false;
      if (o.name.indexOf("Surface") >= 0) bodyMesh = o;
    }
  });
  if (bodyMesh) {
    var jm = null;
    model.traverse(function(o){ if (o.isSkinnedMesh && o !== bodyMesh && o.name.indexOf("Joints") >= 0) jm = o; });
    if (jm) {
      var surfN = bodyMesh.geometry.attributes.position.count;
      var mg = BufferGeometryUtils.mergeGeometries([bodyMesh.geometry, jm.geometry], false);
      if (mg) { bodyMesh.geometry = mg; bodyMesh.userData.surfN = surfN; jm.parent.remove(jm); }
    }
    buildClothes(p, bodyMesh);
    if (p.coat) trenchBelt(p, model, bodyMesh);
    hideCovered(p, bodyMesh);
    costumeBody(p, model, bodyMesh);
  }
  var b = {};
  BONE_NAMES.forEach(function(n){ b[n] = model.getObjectByName("mixamorig" + n); });
  root.updateMatrixWorld(true);
  if (!real) buildHead(p, model, b.Head);
  else {
    if (REAL_MODELS[p.model].ownHair) realHair(p, model, b.Head, b.HeadTop_End);
    else realExtras(p, model, b.Head);
    if (REAL_MODELS[p.model].glasses) realGlasses(model, b.Head, b.HeadTop_End, REAL_MODELS[p.model].sunglasses, REAL_MODELS[p.model].glassesOff);
    if (REAL_MODELS[p.model].earrings) realEarrings(p, model, b.Head);
  }
  buildProps(p, model, b.RightHand);
  if (real && REAL_MODELS[p.model].wardBase && wardToday()[p.id]) { var _rr = p.root; p.root = model; luisRepaint(p); p.root = _rr; }
  var mixer = new T.AnimationMixer(model), CL = real ? CLIPS_R : CLIPS;
  var idle = mixer.clipAction(CL.idle), walk = mixer.clipAction(CL.walk), nod = mixer.clipAction(CL.agree);
  idle.play(); walk.play(); nod.play();
  idle.time = R() * CLIPS.idle.duration; walk.time = R() * CLIPS.walk.duration;
  idle.timeScale = rand(0.85, 1.1);
  walk.setEffectiveWeight(0); nod.setEffectiveWeight(0);
  var proxy = new T.Mesh(new T.CylinderGeometry(0.32, 0.32, 1.8, 10), new T.MeshBasicMaterial({ visible:false }));
  proxy.position.y = 0.9; proxy.userData.pid = p.id; root.add(proxy);
  if (!p.remote) pickables.push(proxy);
  p.root = root; p.head = b.Head;
  p.rig = { root:root, model:model, b:b, mixer:mixer, idle:idle, walk:walk, nod:nod, walkW:0, walkTarget:0, nodW:0, nodTarget:0, sit:1, proxy:proxy };
  p.swivel = 0;
  if (p.remote) { p.sitHeading = 0; p.heading = 0; }
  else {
    p.seat = new V3(p.side * 1.6, 0, p.z);
    p.sitHeading = p.side * Math.PI / 2;
    p.heading = p.sitHeading;
    root.position.copy(p.seat);
  }
  root.rotation.y = p.heading;
  (sc || scene).add(root);
}
var pickables = [];

function updateRig(p, t, dt){
  var r = p.rig;
  r.walkW = lerp(r.walkW, r.walkTarget, 1 - Math.exp(-dt * 6));
  r.nodW = lerp(r.nodW, r.nodTarget, 1 - Math.exp(-dt * 4));
  r.idle.setEffectiveWeight(1 - r.walkW);
  r.walk.setEffectiveWeight(r.walkW);
  r.walk.timeScale = p.pace || 1;
  r.nod.setEffectiveWeight(r.nodW);
  r.mixer.update(dt);
  /* models made with heels read a longer foot: the whole foot (skin and swapped shoe together) is scaled down,
     so the shoe never ends up smaller than the foot inside it */
  if (p.footScale && r.b.LeftFoot && r.b.RightFoot) { r.b.LeftFoot.scale.setScalar(p.footScale); r.b.RightFoot.scale.setScalar(p.footScale); }
  var sit = ease(r.sit);
  r.model.position.y = -(p.seatDrop || SEAT_DROP) * sit - (p.footDrop || 0) - (p.footFix || 0) * (1 - sit) + (p.seatFix || 0) * sit + (p.emoY || 0);
  r.proxy.scale.y = 1 - 0.3 * sit; r.proxy.position.y = 0.9 * (1 - 0.3 * sit);
  r.root.rotation.y = p.heading + p.swivel + (p.emoYaw || 0);
  /* leaning back too far on the chair: the whole body tips, wobbles and comes back */
  var tilt = 0;
  if (p.act && p.act.n === "wobble") { var wu = t - p.act.t0; tilt = -0.2 * bump(wu, 0.05, p.act.dur - 0.5, 0.35) * (1 + 0.35 * Math.sin(wu * 13)); }
  r.root.rotation.x = tilt;
  /* standing still: the weight moves from one foot to the other */
  var standing = (p.state === "visit" || p.state === "stay" || (p.standW || 0) > 0.6) && !p.remote;
  r.root.rotation.z = (standing ? 0.022 * Math.sin(t * 0.42 + (p.mSeed || 0)) : 0) + (p.emoTilt || 0);
  r.root.updateMatrixWorld(true);
  _rq.copy(r.root.quaternion);
  var b = r.b, i, n;
  /* mood and energy shape posture: low mood slumps, high mood sits up */
  /* upright and quick in the morning, sinking into the chair late in the afternoon */
  var slump = clamp(-p.mood.v, 0, 1) * 0.6 + (1 - p.needs.energy) * 0.25 - clamp(p.mood.v, 0, 1) * 0.1 + (DAY.h > 15 ? 0.12 : DAY.h < 10 ? -0.06 : 0);
  var MV = mv(p), tempo = (8 + 5 * p.needs.energy + 2 * Math.max(0, p.mood.v)) * MV.type * (p.lateToday && DAY.h > 16.3 ? 1.3 : 1);
  var atDesk = Math.max(sit, p.standW || 0);
  if (atDesk > 0.001) {
    var ty = p.typeAmp || 0, ma = p.mouseAmp || 0;
    /* mouse work: slow drifts, quick drags now and then, and short clicks */
    var mDx = 0.07 * Math.sin(t * 0.9 + (p.mSeed || (p.mSeed = R() * 6.28))) + 0.05 * Math.sin(t * 2.3) * Math.max(0, Math.sin(t * 0.37 + (p.mSeed || (p.mSeed = R() * 6.28))));
    var mDz = 0.05 * Math.sin(t * 0.7 + 1.3 + (p.mSeed || (p.mSeed = R() * 6.28)));
    var mClick = Math.max(0, Math.sin(t * 5.1 + (p.mSeed || (p.mSeed = R() * 6.28)))) > 0.97 ? 0.12 : 0;
    if (p.mouseM) {
      var mb = p.mouseM.userData.base;
      p.mouseM.position.set(mb.x - mDx * 0.25 * ma + (p.act && p.act.n === "write" ? 0.14 : 0), mb.y, mb.z - mDz * 0.25 * ma + (p.act && p.act.n === "write" ? -0.12 : 0));
      p.mouseM.rotation.y = -mDx * 0.6 * ma;
    }
    for (i = 0; i < ORDER.length; i++) {
      n = ORDER[i];
      var d = SEATED[n];
      if (n === "Spine1" || n === "Spine2") d = v3a(SCR, d[0], d[1], d[2] + slump * 0.16 + MV.lean);
      else if (n === "Head") d = v3a(SCR, d[0], d[1], d[2] + slump * 0.3);
      if (ty > 0.02 && (n === "LeftHand" || n === "RightHand")) {
        var ph = n === "LeftHand" ? 0 : 1.7;
        d = v3a(SCR, d[0], d[1] + ty * 0.22 * Math.max(0, Math.sin(t * tempo + ph + Math.sin(t * 1.7 + ph) * 2)), d[2]);
      }
      if (ty > 0.02 && (n === "LeftForeArm" || n === "RightForeArm")) d = v3a(SCR, d[0], d[1] + ty * 0.03 * Math.sin(t * 7 + (n === "LeftForeArm" ? 0 : 2)), d[2]);
      if (p.act && p.act.n === "write" && n === "RightForeArm") d = v3a(SCR, d[0] + 0.05 * Math.sin(t * 9) + 0.03 * Math.sin(t * 2.3), d[1], d[2] + 0.02 * Math.sin(t * 4.1));
      if (p.act && p.act.n === "write" && n === "RightHand") d = v3a(SCR, d[0], d[1] - 0.12 + 0.05 * Math.sin(t * 13), d[2]);
      if (ma > 0.02 && MOUSE_POSE[n]) {
        var mp = MOUSE_POSE[n], mx = n === "RightForeArm" ? mDx : 0, my = n === "RightHand" ? -mClick : 0;
        d = v3a(SCR, lerp(d[0], mp[0] + mx, ma), lerp(d[1], mp[1] + my, ma), lerp(d[2], mp[2] + (n === "RightForeArm" ? mDz : 0), ma));
      }
      /* fitted to each body: shins angle so the feet rest on the floor (not through it), forearms reach the desk top */
      if (n === "LeftUpLeg" || n === "RightUpLeg" || n === "LeftLeg" || n === "RightLeg" || n === "LeftFoot" || n === "RightFoot" || ((n === "LeftForeArm" || n === "RightForeArm") && !(p.act && ACTS[p.act.n] && ACTS[p.act.n][n]))) d = fitSeated(p, b, n, d);
      /* the way they sit right now: legs crossed, feet up on the chair, leaning back or in */
      if (p.postCur && p.postW > 0.001) { var pd = POSTURE[p.postCur][n]; if (pd) d = v3a(SCR, lerp(d[0], pd[0], p.postW), lerp(d[1], pd[1], p.postW), lerp(d[2], pd[2], p.postW)); }
      if (MV.bounce && !p.postCur && (n === "LeftLeg" || n === "RightLeg") && !p.remote) {
        var spell = Math.max(0, Math.sin(t * 0.11 + (p.mSeed || 0) * 3));
        if (spell > 0.35 && (n === "RightLeg") === ((p.mSeed || 0) > 3.14)) d = v3a(SCR, d[0], d[1], d[2] + MV.bounce * 0.07 * (spell - 0.35) * Math.sin(t * 15));
      }
      /* standing at the desk: the arms and the back still work at the desk, the legs stand */
      var wn = (n.indexOf("Leg") >= 0 || n.indexOf("Foot") >= 0) ? sit : atDesk;
      if (wn > 0.001) aim(b[n], b[CHILD[n]], d, n === "Head" ? wn * 0.6 : wn, _rq);
    }
  }
  if (sit < 0.99) {
    aim(b.Spine1, b.Spine2, [0, 1, 0.04 + slump * 0.2], (1 - sit) * 0.7, _rq);
    aim(b.Head, b.HeadTop_End, [0, 1, 0.1 + slump * 0.28], (1 - sit) * 0.35, _rq);
  }
  /* rolling over in the chair: hands go to the armrests instead of staying on the keyboard */
  if (p.roll > 0.01 && !p.remote) {
    var wr = clamp(p.roll * 3, 0, 1) * sit;
    for (i = 0; i < ORDER.length; i++) { n = ORDER[i]; var dr = ACTS.armrest[n]; if (dr) aim(b[n], b[CHILD[n]], dr, wr, _rq); }
  }
  var a = p.act;
  if (a) {
    var u = t - a.t0, w = bump(u, 0, a.dur, 0.45) * (1 - (p.emoMute || 0));
    if (w > 0.001) {
      var set = ACTS[a.n] || {};
      for (i = 0; i < ORDER.length; i++) {
        n = ORDER[i];
        var dd = set[n];
        if (!dd) continue;
        if (a.n === "wobble" && (n === "LeftForeArm" || n === "RightForeArm")) dd = v3a(SCR, dd[0] + 0.5 * Math.sin(t * 16 + (n === "LeftForeArm" ? 0 : 1.4)), dd[1], dd[2]);
        if (a.n === "wipe" && n === "LeftForeArm") dd = v3a(SCR, dd[0] + 0.32 * Math.sin(t * 7), dd[1], dd[2]);
        if (a.n === "eat" && (n === "RightArm" || n === "RightForeArm") && eatDrink(p, t) > 0.001) {
          var edw = eatDrink(p, t), es = n === "RightArm" ? [-0.3, -0.5, 0.6] : [0.3, 0.9, 0.25];
          dd = v3a(SCR, lerp(dd[0], es[0], edw), lerp(dd[1], es[1], edw), lerp(dd[2], es[2], edw));
        } else if (a.n === "eat" && (n === "RightForeArm" || n === "Head")) {
          var ec = biteLift(p, t - a.t0);
          if (n === "RightForeArm") dd = v3a(SCR, dd[0] - 0.08 * (1 - ec), dd[1] + 0.35 * ec - 0.3 * (1 - ec), dd[2] - 0.3 * ec);
          else dd = v3a(SCR, dd[0], dd[1], dd[2] - 0.22 * ec + (biteChew(p, t - a.t0) ? 0.03 * Math.sin(t * 10) : 0));
        }
        if (a.bump && (n === "RightArm" || n === "RightForeArm")) { var bw = clamp(Math.min(t - a.bump[0], a.bump[1] - t) / 0.4, 0, 1); if (bw > 0) dd = v3a(SCR, lerp(dd[0], n === "RightArm" ? -0.05 : -0.02, bw), lerp(dd[1], n === "RightArm" ? -0.12 : 0.02, bw), lerp(dd[2], 1, bw)); }
        if (a.n === "fist" && n === "RightForeArm") dd = v3a(SCR, dd[0], dd[1], dd[2] + 0.25 * Math.max(0, Math.sin(t * 11)));
        if (a.n === "warmhands" && (n === "LeftForeArm" || n === "RightForeArm")) dd = v3a(SCR, dd[0], dd[1] + 0.12 * Math.sin(t * 14 + (n === "LeftForeArm" ? 0 : Math.PI)), dd[2]);
        if (a.n === "tidy" && (n === "LeftForeArm" || n === "RightForeArm")) dd = v3a(SCR, dd[0] + 0.25 * Math.sin(t * 2.2 + (n === "LeftForeArm" ? 0 : 1.5)), dd[1], dd[2]);
        if (a.n === "fixprinter" && n === "RightForeArm") dd = v3a(SCR, dd[0] + 0.15 * Math.sin(t * 5), dd[1], dd[2]);
        if (a.n === "rubeyes" && (n === "LeftForeArm" || n === "RightForeArm")) dd = v3a(SCR, dd[0] + 0.06 * Math.sin(t * 9), dd[1], dd[2]);
        if (a.n === "wave" && n === "RightForeArm") dd = v3a(SCR, dd[0] + 0.45 * Math.sin(t * 9), dd[1], dd[2]);
        if (a.n === "throw" && (n === "RightArm" || n === "RightForeArm")) { var thu = clamp((t - a.t0 - 0.35) / 0.35, 0, 1); dd = n === "RightArm" ? v3a(SCR, -0.3, lerp(0.75, 0.35, thu), lerp(-0.25, 0.95, thu)) : v3a(SCR, -0.1, lerp(0.9, 0.25, thu), lerp(-0.2, 1, thu)); }
        if (a.n === "hoop" && (n === "RightArm" || n === "RightForeArm")) { var hpu = clamp((t - a.t0 - 2) / 0.3, 0, 1); dd = n === "RightArm" ? v3a(SCR, -0.3, lerp(0.75, 0.5, hpu), lerp(-0.25, 0.9, hpu)) : v3a(SCR, -0.1, lerp(0.9, 0.45, hpu), lerp(-0.2, 1, hpu)); }
        if (a.n === "swat" && (n === "RightArm" || n === "RightForeArm")) { var swu = clamp((t - a.t0 - 1.37) / 0.13, 0, 1); dd = n === "RightArm" ? v3a(SCR, lerp(-0.35, -0.15, swu), lerp(0.7, -0.5, swu), lerp(0.35, 0.85, swu)) : v3a(SCR, lerp(-0.1, -0.05, swu), lerp(0.85, -0.45, swu), lerp(0.45, 1, swu)); }
        if (a.n === "sidebend" && (n === "Spine1" || n === "Spine2")) { var sb = 0.42 * Math.sin((t - a.t0) * 1.6); dd = v3a(SCR, sb * (n === "Spine1" ? 1 : 0.7), 1, 0); }
        if (a.n === "sidebend" && (n === "LeftArm" || n === "RightArm")) { var sb2 = 0.5 * Math.sin((t - a.t0) * 1.6); dd = v3a(SCR, dd[0] + sb2, dd[1], dd[2]); }
        if (a.n === "march" && (n === "LeftUpLeg" || n === "RightUpLeg" || n === "LeftLeg" || n === "RightLeg" || n === "LeftArm" || n === "RightArm")) {
          var mph = Math.sin((t - a.t0) * 5.2) * (n.indexOf("Left") === 0 ? 1 : -1), lift = Math.max(0, mph);
          if (n === "LeftUpLeg" || n === "RightUpLeg") dd = v3a(SCR, dd[0], -1 + 0.7 * lift, 0.05 + 1.0 * lift);
          else if (n === "LeftLeg" || n === "RightLeg") dd = v3a(SCR, dd[0], -1, -0.05 - 0.15 * lift);
          else dd = v3a(SCR, dd[0], dd[1], 0.1 - 0.55 * mph);
        }
        if (a.n === "toast" && (n === "RightArm" || n === "RightForeArm")) {
          /* up for the cheers, a little clink forward, then a sip */
          var ck = bump(t - a.t0, 1.4, 2.0, 0.3), dr = bump(t - a.t0, 8.5, 11, 0.6);
          dd = v3a(SCR, dd[0], dd[1] + 0.12 * ck, dd[2] + 0.25 * ck);
          if (n === "RightArm") dd = v3a(SCR, lerp(dd[0], -0.3, dr), lerp(dd[1], -0.5, dr), lerp(dd[2], 0.6, dr));
          else dd = v3a(SCR, lerp(dd[0], 0.3, dr), lerp(dd[1], 0.9, dr), lerp(dd[2], 0.25, dr));
        }
        if ((a.n === "talk" || a.n === "answer") && n === "RightForeArm") dd = v3a(SCR, dd[0] + 0.15 * MV.hands * Math.sin(t * 4.3), dd[1] + 0.2 * MV.hands * Math.sin(t * 3.1), dd[2]);
        if (a.n === "turn" && n === "RightForeArm" && p.sayText) dd = v3a(SCR, dd[0] + 0.1 * MV.hands * Math.sin(t * 3.7), dd[1] + 0.25 * Math.min(1.3, MV.hands) + 0.18 * MV.hands * Math.sin(t * 2.9), dd[2]);
        aim(b[n], b[CHILD[n]], dd, w, _rq);
      }
      if (a.n === "turn" || a.n === "answer") {
        var yaw = p.remote ? 0 : a.n === "answer" ? camYaw(p) : (a.target && !a.target.remote ? yawTo(p, a.target) : 0);
        yaw = clamp(yaw, -2.2, 2.2);
        yawBone(b.Spine1, clamp(yaw * 0.25, -0.45, 0.45) * w);
        yawBone(b.Head, clamp(yaw * 0.55, -1.0, 1.0) * w);
      } else if (a.n === "twist") {
        var tws = 0.7 * Math.sin((t - a.t0) * 1.5) * w;
        yawBone(b.Spine1, tws * 0.6); yawBone(b.Spine2, tws * 0.4); yawBone(b.Head, -tws * 0.3);
      } else if (a.n === "leanFire") {
        yawBone(b.Spine1, -0.3 * w); yawBone(b.Head, -0.55 * w);
      }
    }
    if (p.mug) p.mug.visible = a.n === "sip" && w > 0.3;
    if (a.n === "toast" && !p.toastCup) p.toastCup = makeToastCup();
    if (p.selfiePhone && a.n !== "selfie") p.selfiePhone.visible = false;
    if (p.toastCup) {
      p.toastCup.visible = a.n === "toast" && w > 0.25 && p.root.visible;
      if (p.toastCup.visible) { b.RightHand.getWorldPosition(_fa); b.RightHandMiddle1.getWorldPosition(_fb); p.toastCup.position.copy(_fa).lerp(_fb, 0.55); p.toastCup.position.y += 0.02; p.toastCup.rotation.set(0, p.heading, 0); }
    }
    if (p.cup && a.n === "sip" && !(MISHAP.cur && MISHAP.cur.cup === p.cup)) { p.cup.visible = !p.mug.visible; p.cupHid = !p.cup.visible; }
    if (p.notebook) {
      var nbOn = a.n === "write" && w > 0.04;
      p.notebook.visible = nbOn;
      /* slides up from below the desk edge (out of the bag) and back down at the end */
      if (nbOn) { var e = clamp(w * 1.6, 0, 1); p.notebook.position.set(0.25 + 0.25 * (1 - e), 0.7625 - 0.25 * (1 - e), -0.48 + 0.2 * (1 - e)); }
      if (p.pen) {
        p.pen.visible = nbOn && w > 0.5;
        if (p.pen.visible) { b.RightHand.getWorldPosition(_fa); b.RightHandMiddle1.getWorldPosition(_fb); p.pen.position.copy(_fa).lerp(_fb, 0.6); p.pen.position.y -= 0.035; p.pen.rotation.set(0.5, p.root.rotation.y + p.swivel, 0.35); }
      }
    }
    if (p.phone) p.phone.visible = a.n === "phone" && w > 0.3;
    callProp(p, b, a.n === "call" && w > 0.3);
    if (p.food) foodInHand(p, b, t, a, w);
    if (p.swatch) p.swatch.visible = (a.n === "swatch" || a.n === "checklist") && w > 0.2;
  } else {
    if (p.mug) p.mug.visible = false;
    if (p.toastCup) p.toastCup.visible = false;
    if (p.selfiePhone) p.selfiePhone.visible = false;
    if (p.cupHid) { p.cupHid = false; p.cup.visible = true; }
    if (p.notebook) p.notebook.visible = false;
    if (p.pen) p.pen.visible = false;
    if (p.phone) p.phone.visible = false;
    if (p.callPh) p.callPh.visible = false;
    if (p.food) p.food.visible = false;
    if (p.handGlass) p.handGlass.visible = false;
    if (p.deskGlass) p.deskGlass.visible = lunchNow(p) === "desk" && p.state === "sit";
    if (p.swatch) p.swatch.visible = false;
  }
  /* mission selfie: the phone hand goes to a point up and in front of the face, the peace hand next to the face */
  if (a && (a.n === "selfie" || a.n === "peace") && !p.remote && b.Head) poseHandIK(p, t, a);
  /* eating at the desk: the fork goes down into the bowl and up to the mouth (arm IK between the two) */
  if (a && a.n === "eat" && p.lunchBox && lunchNow(p) === "desk" && !p.remote && b.Head) eatArm(p, t, a);
  /* carrying the fireplace box: both hands on it */
  if (p.trip && p.trip.carry && p.state === "walk" && !p.remote) carryArms(p, t);
  emotePose(p, t, b, _rq);
  /* breathing */
  if (r.walkW < 0.5) { b.Spine2.rotation.x += 0.014 * Math.sin(t * 1.45 + (p.mSeed || 0)); }
  /* a laugh: head back, shoulders bouncing */
  if (p.laughUntil && t < p.laughUntil) {
    var lw = bump(p.laughUntil - t, 0, 1.6, 0.3);
    aim(b.Head, b.HeadTop_End, [0, 1, -0.25 + 0.1 * Math.sin(t * 17)], 0.45 * lw, _rq);
    b.Spine2.rotation.x += 0.04 * lw * Math.sin(t * 17);
  }
  /* looking around: the head (and a little of the chest) follows whatever caught their eye */
  if (p.gazeYaw && Math.abs(p.gazeYaw) > 0.01 && !(a && (a.n === "turn" || a.n === "answer" || a.n === "leanFire"))) {
    yawBone(b.Spine1, clamp(p.gazeYaw * 0.18, -0.3, 0.3) * sit);
    yawBone(b.Head, clamp(p.gazeYaw * 0.6, -1.0, 1.0));
  }
  var f = p.face;
  if (f) {
    if (!p.blinkAt || t > p.blinkAt) { p.blinkAt = t + rand(2.2, 6); p.blinkT = t; }
    var bl = t - p.blinkT < 0.13 ? 0.12 : 1;
    /* expression from mood, brief smiles in friendly chats and after a request is sorted */
    var MOODX = { excited:1, great:1, good:0.75, okay:0, tired:-0.5, stressed:-0.75, off:-0.45 };
    var want = MOODX[p.mood.kind] || 0;
    if (p.alwaysSmile) want = Math.max(want, 0.9);
    if (p.chatWith && want < 0.8) want = 0.8;
    if (p.smileUntil && t < p.smileUntil) want = 1;
    p.expr = lerp(p.expr === undefined ? want : p.expr, want, 1 - Math.exp(-dt * 3));
    var sm = Math.max(0, p.expr), fr = Math.max(0, -p.expr);
    f.eyes[0].scale.y = bl * (1 - 0.3 * sm); f.eyes[1].scale.y = bl * (1 - 0.3 * sm);
    f.brows.forEach(function(br){ br.rotation.z = -br.userData.s * (0.1 - 0.28 * fr + 0.06 * sm); br.position.y = 1.69 + 0.003 * sm - 0.003 * fr; });
    f.curve.position.x = 0;
    var talking = (p.answering && t < p.answering && t > (p.speakFrom || 0)) || !!p.sayText || (a && a.n === "talk" && t - a.t0 < a.dur);
    var open = talking ? 0.3 + 0.7 * Math.abs(Math.sin(t * 12.5 + Math.sin(t * 3.3) * 2.2)) : 0;
    p.mouthOpen = lerp(p.mouthOpen || 0, open, 1 - Math.exp(-dt * 18));
    f.mouth.scale.y = f.mouth.userData.base * (1 + p.mouthOpen * 2.4);
    /* the arc shows the expression; while the mouth opens to talk it eases out */
    var e = p.expr, show = Math.abs(e) > 0.12 && p.mouthOpen < 0.35;
    f.curve.visible = show;
    f.mouth.visible = !show || p.mouthOpen > 0.05;
    if (show) {
      f.curve.rotation.z = e > 0 ? Math.PI : 0;
      f.curve.scale.set(1 + 0.25 * Math.abs(e), 0.35 + 0.75 * Math.abs(e), 1);
      f.curve.position.y = e > 0 ? 1.624 : 1.611;
    }
  }
}
var lookV = new V3(), _inv = new T.Quaternion();
function yawTo(p, q){
  lookV.copy(q.root.position).sub(p.root.position);
  _inv.copy(p.root.quaternion).invert();
  lookV.applyQuaternion(_inv);
  return Math.atan2(lookV.x, lookV.z);
}
function camYaw(p){
  lookV.copy(camDir); lookV.y = 0;
  _inv.copy(p.root.quaternion).invert();
  lookV.applyQuaternion(_inv);
  return Math.atan2(lookV.x, lookV.z);
}

/* ---------- behaviour: a small needs-based agent per person ----------
   Needs start from the day's seeded stream (the same for every viewer). Each person keeps
   energy, focus, social and coffee needs that drift over time, and every few seconds scores
   what to do next from those needs, their personality and what the others are doing. */
function rand(a, b){ return a + R() * (b - a); }
function choose(arr){ return arr[Math.floor(R() * arr.length)]; }
function shuffle(a){ for (var i = a.length - 1; i > 0; i--) { var j = Math.floor(R() * (i + 1)), x = a[i]; a[i] = a[j]; a[j] = x; } return a; }

var PERSONA = {
  luis:      { focus:1.6, social:0.25, shop:0.2, coffee:0.8, breaky:0.6 },
  stephanie: { focus:0.9, social:1.0, shop:1.35, coffee:0.9, breaky:0.8 },
  debbie:    { focus:0.9, social:1.0, shop:1.35, coffee:0.7, breaky:0.8 },
  olivia:    { focus:1.0, social:0.85, shop:0.7, coffee:0.9, breaky:0.9 },
  carla:     { focus:0.8, social:1.45, shop:0.9, coffee:1.0, breaky:0.8 },
  erica:     { focus:0.9, social:0.9, shop:0.6, coffee:1.1, breaky:0.6 },
  allyson:   { focus:0.9, social:0.9, shop:0.6, coffee:1.1, breaky:0.6 },
  marissa:   { focus:1.0, social:1.0, shop:0.9, coffee:1.1, breaky:0.8 },
  nolan:{ focus:0.5, social:1.5, shop:1, coffee:1, breaky:0.5 }, elena:{ focus:0.5, social:1.5, shop:1, coffee:1, breaky:0.5 },
  tessa:{ focus:0.5, social:1.2, shop:1, coffee:1, breaky:0.5 }, grant:{ focus:0.5, social:1.1, shop:1, coffee:1, breaky:0.5 },
  hana:{ focus:0.5, social:1.2, shop:1, coffee:1, breaky:0.5 }, itsam:{ focus:0.5, social:0.8, shop:1, coffee:1, breaky:0.5 }
};
/* body language, one per person, following their personality:
   type = typing speed, lean = sits leaning in (+) or upright (-), swivel = rocks the chair while thinking,
   bounce = jiggles a leg, curious = looks around, walk = walking speed, hands = how much they gesture when talking */
/* ---------- how each person sits ----------
   Postures override the legs (and the back) while they keep working with their hands.
   Directions are in the body's own space: x to their left, y up, z forward. */
var POSTURE = {
  /* right leg over the left */
  crossR:{ RightUpLeg:[0.3, 0.12, 1], RightLeg:[0.22, -0.9, 0.15], RightFoot:[0.1, -0.25, 1] },
  /* left leg over the right */
  crossL:{ LeftUpLeg:[-0.3, 0.12, 1], LeftLeg:[-0.22, -0.9, 0.15], LeftFoot:[-0.1, -0.25, 1] },
  /* both feet up on the seat, cross-legged: Erica's favourite when she wants to be comfy */
  feetUp:{ LeftUpLeg:[0.78, 0.02, 0.62], LeftLeg:[-0.86, -0.12, 0.22], LeftFoot:[-0.55, -0.3, -0.6],
           RightUpLeg:[-0.78, 0.06, 0.62], RightLeg:[0.86, 0.0, 0.18], RightFoot:[0.55, -0.3, -0.6], Spine1:[0, 1, 0.05] },
  /* sitting back in the chair */
  recline:{ Spine1:[0, 1, -0.16], Spine2:[0, 1, -0.1], Head:[0, 1, 0.12] },
  /* perched forward, close to the screen */
  edge:{ Spine1:[0, 1, 0.24], Spine2:[0, 1, 0.2], Head:[0, 1, 0.35] },
  /* one ankle tucked behind the other under the chair */
  tuck:{ LeftLeg:[0.05, -1, -0.45], LeftFoot:[0.05, -0.6, 0.8], RightLeg:[-0.02, -1, -0.3] }
};
/* each person: how often they shift (seconds between changes) and what they like, with weights ("" = plain sitting) */
var SITS = {
  erica:{ every:[240, 600], opts:[["", 5], ["crossR", 2.5], ["feetUp", 1.6], ["recline", 1]] },
  allyson:{ every:[150, 360], opts:[["", 3], ["crossL", 3], ["crossR", 1.5], ["recline", 1.5]] },
  stephanie:{ every:[180, 420], opts:[["", 4], ["crossR", 2], ["crossL", 1.5], ["tuck", 1.5]] },
  debbie:{ every:[420, 900], opts:[["", 7], ["tuck", 1.5], ["recline", 1]] },
  olivia:{ every:[200, 480], opts:[["", 3], ["crossL", 2.5], ["edge", 2], ["tuck", 1]] },
  carla:{ every:[60, 170], opts:[["", 2], ["crossR", 2], ["crossL", 2], ["recline", 1.5], ["edge", 1.5], ["tuck", 1.5]] },
  luis:{ every:[180, 420], opts:[["", 3], ["edge", 3.5], ["recline", 1], ["tuck", 1.5]] },
  marissa:{ every:[200, 460], opts:[["", 3], ["crossL", 2], ["tuck", 1.5], ["recline", 1.5]] },
  _:{ every:[300, 700], opts:[["", 5], ["crossR", 1], ["recline", 1]] }
};
/* ---------- standing desks ----------
   Now and then Olivia, Erica, Allyson and Luis raise the desk and work standing for a while (10 to 30 minutes),
   then lower it and sit again. Stand up first, then the desk motor runs; on the way back, desk down first. */
var STANDERS = { olivia:[1500, 4200], erica:[1800, 5400], allyson:[1800, 5400], luis:[1200, 3600] };
var LIFT_H = 0.27, _standV = new V3();
var STAND_FORCE = /[?&]stand=1/.test(location.search || "");
/* test switches from the address, read once (the director runs thousands of steps) */
var Q_PLYTIX = /[?&]plytix=down/.test(location.search || ""), Q_COLD = /[?&]cold=1/.test(location.search || ""), Q_GUEST = (/[?&]guest=([a-z]+)/.exec(location.search || "") || [])[1];
/* director: when to stand and when to sit back down. The desk and body follow from those times (standAt). */
function simStand(p, t){
  var range = STANDERS[p.id];
  if (!range || !p.deskGroup || !p.deskGroup.userData.lift) return;
  if (!p.standNext) p.standNext = t + (STAND_FORCE ? 4 : rand(60, range[0]));
  if (!p.standOn && t > p.standNext && !p.act && p.state === "sit" && !p.chatWith && !p.visitor && !p.answering && visAt(p, t) && !(rollAt(p, t) > 0.01) && !lunchNow(p) && !homeNow(p)) { p.standOn = true; p.standAt = t; p.standOffAt = null; p.standEnd = t + (STAND_FORCE ? 9999 : rand(600, 1800)); p.posture = null; }
  if (p.standOn && (t > p.standEnd || p.state !== "sit" || lunchNow(p) || homeNow(p))) standOff(p, t);
}
function standOff(p, t){
  if (!p.standOn) return;
  var s0 = standAt(p, t);
  p.standOn = false; p.standOffAt = t; p.standW0 = s0.w; p.standL0 = s0.lift; p.standFast = p.state !== "sit";
  p.standNext = t + rand(STANDERS[p.id][0], STANDERS[p.id][1]);
}
/* order: stand (1.4 s), then the desk goes up; desk down first, then sit */
function standAt(p, t){
  var out = standAt.o;
  out.w = 0; out.lift = 0;
  if (p.standOn && p.standAt !== undefined) {
    var e = t - p.standAt;
    out.w = clamp(e / 1.4, 0, 1); out.lift = e > 1.4 ? Math.min(LIFT_H, (e - 1.4) * 0.045) : 0;
  } else if (p.standOffAt !== null && p.standOffAt !== undefined) {
    var f = t - p.standOffAt, w0 = p.standW0 || 0, l0 = p.standL0 || 0;
    if (p.standFast) { out.lift = Math.max(0, l0 - f * 0.09); out.w = Math.max(0, w0 - f / 0.3); }
    else { out.lift = Math.max(0, l0 - f * 0.045); var tl = Math.max(0, (l0 - 0.02) / 0.045); out.w = f < tl ? w0 : Math.max(0, w0 - (f - tl) / 1.4); }
  }
  return out;
}
standAt.o = { w:0, lift:0 };
function standW(p, t){ return standAt(p, t).w; }
/* drawing: desk height, chair pushed back */
function standPose(p, t){
  var lift = p.deskGroup, sa = standAt(p, t);
  p.standW = sa.w;
  if (!STANDERS[p.id] || !lift || !lift.userData.lift) return;
  lift.position.y = sa.lift;
  if (p.state !== "sit" && p.standW > 0) p.rig.sit = 0;
  if (p.chairG && p.chairBase && !(p.roll > 0.01) && (p.standW > 0 || p.standWas)) { p.chairG.position.copy(p.chairBase); p.chairG.position.z += 0.42 * ease(p.standW || 0); }
  p.standWas = p.standW > 0;
}
var POSTURE_FORCE = (/[?&]posture=(\w+)/.exec(location.search || "") || [])[1];
/* which way they sit at world time t: a new pick every few minutes from a world schedule (the same on every
   screen, nothing for the director to step), and the plain way while they are not simply sitting */
function postureAt(p, t){
  var seated = p.state === "sit" && !p.emo && visAt(p, t) && !p.remote && !(rollAt(p, t) > 0.01) && !(p.act && p.act.n === "wobble" && t - p.act.t0 <= p.act.dur + 0.5) && !(standW(p, t) > 0.02);
  if (!seated) return null;
  if (POSTURE_FORCE && POSTURE[POSTURE_FORCE]) return POSTURE_FORCE;
  var h = SITS[p.id] || SITS._, key = "post" + p.id, k = gridAt(key, t, (h.every[0] + h.every[1]) / 2, 0.8);
  if (p.postK !== k) {
    var r = wrng(key, k, 1), tot = 0, i, x, pick = "";
    for (i = 0; i < h.opts.length; i++) tot += h.opts[i][1];
    x = r() * tot;
    for (i = 0; i < h.opts.length; i++) { x -= h.opts[i][1]; if (x <= 0) { pick = h.opts[i][0]; break; } }
    p.postK = k; p.postPick = pick || null;
  }
  return p.postPick;
}
/* drawing: settle out of the old posture before moving into the new one */
function postureTick(p, t, dt){
  if (p.postCur !== (p.posture || null)) { p.postW = Math.max(0, (p.postW || 0) - dt * 1.4); if (p.postW <= 0) p.postCur = p.posture || null; }
  else if (p.postCur) p.postW = Math.min(1, (p.postW || 0) + dt * 1.2);
}
var MOVE = {
  carla:{ type:1.2, lean:-0.02, swivel:0.24, bounce:0.7, curious:1.5, walk:1.12, hands:1.7 },
  stephanie:{ type:1.0, lean:0.03, swivel:0.1, bounce:0, curious:1.0, walk:1.0, hands:1.25 },
  debbie:{ type:0.82, lean:0.0, swivel:0, bounce:0.35, curious:1.2, walk:0.9, hands:1.0 },
  olivia:{ type:0.9, lean:0.09, swivel:0.04, bounce:0, curious:0.7, walk:0.95, hands:0.75 },
  luis:{ type:1.4, lean:0.1, swivel:0, bounce:0.45, curious:0.35, walk:1.08, hands:0.6 },
  erica:{ type:1.1, lean:-0.05, swivel:0.12, bounce:0, curious:0.9, walk:1.1, hands:1.35 },
  allyson:{ type:1.0, lean:-0.06, swivel:0.06, bounce:0.2, curious:1.0, walk:1.0, hands:1.0 },
  marissa:{ type:1.05, lean:0.04, swivel:0.06, bounce:0.1, curious:1.0, walk:1.0, hands:1.1 },
  _:{ type:1, lean:0, swivel:0.05, bounce:0, curious:1, walk:1, hands:1 }
};
function mv(p){ return MOVE[p.id] || MOVE._; }
var POOLS = {
  luis:["stretch","headphones","sip","leanBack","headphones","write","write","write"],
  carla:["checklist","call","sip","stretch","wave","call"],
  debbie:["point","sip","phone","point","chin"],
  olivia:["swatch","stretch","sip","swatch","chin","chin"],
  stephanie:["leanFire","phone","sip","leanFire","chin"],
  erica:["phone","sip","phone"],
  allyson:["phone","sip","phone","chin"],
  marissa:["sip","phone","chin","swatch","stretch","sip"],
  nolan:["phone"], elena:["phone"], tessa:["phone"], grant:["phone"], hana:["phone"], itsam:["phone"]
};
var COFFEE_SPOT = new V3(-6.2, 0, 7.0), EXIT_SPOT = new V3(6.2, 0, 7.0);
/* the kind of requests Luis gets every day (public product names only) */
var REQUESTS = {
  stephanie:[
    { say:"Hola! New sell sheet for Ignite Quest, can you add it to the PDPs? US, CA and FR!", task:"adding the Ignite Quest sell sheet to the PDPs in all 3 locales" },
    { say:"The Optimyst Linear sell sheets are ready for the 3 PDPs", task:"uploading the Optimyst Linear sell sheets" },
    { say:"Storm has a new service manual, gracias!", task:"swapping in the new Storm service manual" },
    { say:"The manual is not showing on the RGB Cassette PDP", task:"fixing the manual on the RGB Cassette page" },
    { say:"Can you add the TM after Vital on the Sense and Spark pages?", task:"adding the TM after Vital on the Sense and Spark pages" },
    /* 10 Dec: from the tasks Steph created for Luis in Asana (Nov and Dec) */
    { say:"Hola! New Vital Essence sell sheets, can they go on the PDPs?", task:"adding the new Vital Essence sell sheets" },
    { say:"The Comfort$aver page needs an update, I put it all in Asana", task:"updating the Comfort$aver page" },
    { say:"New 3 part specs for Nova, US, CA and FR please!", task:"loading the new Nova 3 part specs" },
    { say:"Can you put the Key Differences deck on the site?", task:"adding the Key Differences deck" },
    { say:"The weathered concrete Revillusion sizes need updating, 24, 30 and 36", task:"updating the weathered concrete Revillusion sizes" },
    { say:"Can we add the RLG sell sheet to the PDP?", task:"adding the RLG sell sheet to the PDP" }
  ],
  debbie:[
    { say:"Can you add the Equinox sell sheet and owners manual to these products?", task:"adding the Equinox sell sheet and owners manual" },
    { say:"Apéro sell sheets EN and FR, I'll send the list", task:"loading the Apéro sell sheets in EN and FR" },
    { say:"Owners manual for the SoftHeat baseboards please, gracias!", task:"adding the SoftHeat owners manuals" },
    { say:"Update the sell sheets for the Bluetooth thermostats", task:"updating the Bluetooth thermostat sell sheets" },
    { say:"Hola! The Dolce owners manual link goes to the wrong document", task:"fixing the Dolce owners manual link" },
    /* 10 Dec: from the tasks Debbie created for Luis in Asana (Nov) */
    { say:"The Element sell sheets are ready, can you add them?", task:"adding the Element sell sheets" },
    { say:"Allegro 14 has some updates, I sent you the list", task:"updating the Allegro 14 pages" },
    { say:"How are the Cadet F-Series pages coming along?", task:"finishing the Cadet F-Series pages" },
    { say:"Com-Pak needs a few updates on the site", task:"updating the Com-Pak pages" },
    { say:"The LCM information on the site is not right, can you check it?", task:"fixing the LCM information" },
    { say:"I have some garage heater questions for you when you have a minute", task:"answering Debbie's garage heater questions" }
  ],
  erica:[
    { say:"Can we review priorities after my meeting?", task:"getting the priority list ready for Erica" },
    { say:"Can you send me the status on the PDFs?", task:"putting together the PDF status for Erica" },
    { say:"Let's put the dashboards on the agenda", task:"prepping the dashboards for the agenda" }
  ],
  allyson:[
    { say:"Can we review priorities after my meeting?", task:"getting the priority list ready for Allyson" },
    { say:"Can you send me the status on the PDFs?", task:"putting together the PDF status for Allyson" },
    { say:"Let's put the dashboards on the agenda", task:"prepping the dashboards for the agenda" }
  ],
  carla:[ { say:"I need the latest sell sheets for the tradeshow booth", task:"pulling the latest sell sheets for Carla's booth" } ],
  olivia:[ { say:"New lifestyle images are ready for the PDPs", task:"putting Olivia's new lifestyle images on the PDPs" } ],
  marissa:[ { say:"I dropped the new images in the shared folder, can they go on the site?", task:"putting Marissa's new images on the site" } ]
};
var LUIS_REPLIES = ["On it!", "Done, check it in all 3 locales.", "Send me the PDFs.", "On it, give me ten minutes.", "Got it, adding it now.", "Sure, it'll be live today."];
function makeRequest(p, t){
  var req = choose(REQUESTS[p.id]), L = BY.luis;
  L.lastRequest = { from:p.name, task:req.task, t:t };
  L.smileUntil = t + 5; p.smileUntil = t + 6;
  p.lastReqAt = t;
  if (luisDeepWork(L)) moodShift(L, -0.04, "requests keep coming in");
  return [req.say, choose(LUIS_REPLIES)];
}

/* ---------- real clock and the shape of the day ----------
   The office runs on the world clock (server time, Toronto). Mornings are slow and full of coffee, the slump hits after lunch,
   everyone perks up near home time, and heavy weekdays (Monday, Thursday) wear people down faster.
   ?time=16:45 and ?day=fri override the clock for testing. */
/* DAYQ (the ?time= and ?day= overrides) lives with the world time helpers at the top */
var WEEKDAY = ["Sunday","Monday","Tuesday","Wednesday","Thursday","Friday","Saturday"];
var DAY_LOAD = [0.9, 1.35, 1.05, 1.2, 1.3, 1.1, 0.9];
var DAY = {};
function officeNow(){ var d = worldDate(); return { d:d, h:d.getHours() + d.getMinutes() / 60, wd:DAYQ.day >= 0 ? DAYQ.day : d.getDay() }; }
function dayTick(){
  var o = officeNow(), h = o.h, wd = o.wd, fri = wd === 5, wknd = wd === 0 || wd === 6, k, label, bias, coffee, pace;
  if (h < 9) { k = "early"; label = "Waking up"; bias = -0.4; coffee = 2.6; pace = 0.86; }
  else if (h < 10.5) { k = "morning"; label = "Morning coffee rush"; bias = -0.22; coffee = 2.1; pace = 0.92; }
  else if (h < 12) { k = "midmorning"; label = "Getting into it"; bias = 0; coffee = 1; pace = 1; }
  else if (h < 13.5) { k = "lunch"; label = "Lunch time"; bias = 0.15; coffee = 0.7; pace = 1; }
  else if (h < 15) { k = "slump"; label = "Post-lunch slump"; bias = -0.18; coffee = 1.5; pace = 0.93; }
  else if (h < 16.25) { k = "afternoon"; label = fri ? "Friday afternoon" : "Afternoon push"; bias = fri ? 0.15 : 0; coffee = 1; pace = 1; }
  else if (h < 17) { k = "homesoon"; label = "Almost home time"; bias = fri ? 0.6 : 0.4; coffee = 0.5; pace = 1.08; }
  else { k = "after"; label = "Overtime"; bias = fri ? 0.5 : 0.3; coffee = 0.4; pace = 1.04; }
  var load = DAY_LOAD[wd];
  DAY = { key:k, label:label, wd:wd, wdName:WEEKDAY[wd], fri:fri, h:h, d:o.d, load:load, coffee:coffee, pace:pace,
    bias:bias - (load - 1) * 0.55 - (wknd ? 0.1 : 0), homeSoon:k === "homesoon" || k === "after" };
  DAY.holiday = holidayNow();
  /* Monday to Friday only: the weekend is closed like a holiday, lights off until Monday */
  DAY.wknd = wknd; DAY.closed = !!DAY.holiday || wknd;
  if (DAY.holiday) DAY.label = DAY.holiday + ", office closed";
  else if (wknd) DAY.label = "Weekend, office closed";
  /* the last three working days of the month: reports, pressure, less chatting */
  var dkey = o.d.getFullYear() * 10000 + o.d.getMonth() * 100 + o.d.getDate();
  if (dayTick.eomKey !== dkey) {
    var dd = new Date(o.d), left = 0; for (var i = 1; i <= 6; i++) { dd.setDate(dd.getDate() + 1); if (dd.getMonth() !== o.d.getMonth()) break; if (dd.getDay() > 0 && dd.getDay() < 6) left++; }
    dayTick.eomKey = dkey; dayTick.left = left;
  }
  DAY.eom = !wknd && dayTick.left < 3 && !DAY.holiday;
  if (DAY.eom && !DAY.holiday && k !== "lunch") DAY.label = "Month end crunch";
  if (typeof teamCallNow === "function" && teamCallNow()) DAY.label = "Friday team call";
  return DAY;
}
dayTick();
function moodTarget(p){ return clamp(MOODS[p.mood.base].v + DAY.bias * (p.dayK || 1), -1, 1); }

/* a person at the start of the world's day (SIM.START): at home, with the day's own needs, mood and timings */
function simResetPerson(p, i, T0){
  p.idx = i; p.pace = 1; p.nextAct = T0 + rand(3, 10);
  p.w = PERSONA[p.id];
  p.dayK = rand(0.7, 1.3);
  /* end of the day: Luis leaves at 4, everyone else between 4:45 and 5 */
  p.leaveH = p.id === "luis" ? 16 : rand(16.75, 16.97);
  if (!p.guest && !p.remote) p.leaveH = leaveOf(p);
  p.needs = { energy:clamp(rand(0.45, 1) - 0.25 - (DAY.load - 1) * 0.5, 0.12, 1), focus:rand(0.3, 0.9), social:rand(0, 0.6), coffee:clamp(rand(0, 0.55) + 0.3, 0, 1) };
  p.state = "sit"; p.t0 = T0; p.dur = 0;
  p.decideAt = T0 + rand(4, 45);
  p.typeOn = R() < 0.7; p.typeNext = T0 + rand(0.5, 5); p.lastT = T0; NAPS[p.idx] = 0;
  p.act = null; p.trip = null; p.chatWith = null; p.visitor = null;
  if (p.walker) p.cal = { next:T0 + rand(3, 20) * 60 };
  rollMood(p);
  p.mSeed = 0.5 + (i * 2.399) % 5.6;
  if (p.remote) return;
  if (p.guest) { p.state = "gone"; return; }
  /* the office is empty in the morning: everyone starts at home and walks in at their arrival time */
  p.trip = { kind:"home", target:null, path:aislePath(p.seat, p.side, EXIT_SPOT, 0), back:false };
  p.state = "away"; p.dur = 0;
}

/* ---------- paths along the aisle (keep right, so people pass each other) ---------- */
var tmpPos = new V3();
function makePath(pts){
  var clean = [pts[0]];
  for (var i = 1; i < pts.length; i++) if (pts[i].distanceTo(clean[clean.length - 1]) > 0.01) clean.push(pts[i]);
  var cum = [0];
  for (i = 1; i < clean.length; i++) cum.push(cum[i - 1] + clean[i].distanceTo(clean[i - 1]));
  return { pts:clean, cum:cum, L:cum[cum.length - 1] };
}
function along(w, d){
  d = clamp(d, 0, w.L);
  var i = 1;
  while (i < w.cum.length - 1 && w.cum[i] < d) i++;
  var a = w.pts[i - 1], b = w.pts[i], seg = w.cum[i] - w.cum[i - 1];
  tmpPos.lerpVectors(a, b, seg > 0 ? (d - w.cum[i - 1]) / seg : 0);
  return Math.atan2(b.x - a.x, b.z - a.z);
}
function aislePath(a, aSide, b, bSide){
  var dir = Math.sign(b.z - a.z) || 1, lane = dir > 0 ? -0.3 : 0.3;
  var pts = [a.clone()];
  if (aSide) pts.push(new V3(aSide * 0.95, 0, a.z));
  pts.push(new V3(lane, 0, a.z + dir * 0.3));
  pts.push(new V3(lane, 0, b.z - dir * 0.3));
  if (bSide) pts.push(new V3(bSide * 0.95, 0, b.z));
  pts.push(b.clone());
  return makePath(pts);
}
/* ---------- walking as a function of time ----------
   A walk is a path, a start time and a fixed speed profile (speed up, cruise, slow down), so where someone is on it
   is the same on every screen at the same second. People keep right on the aisle; someone who would bump into a
   walker already on the way waits a moment before setting off (decided once, when the walk starts). */
var WALK_ACC = 0.5, WALK_DEC = 0.7;
function walkPlan(path, vmax){
  var L = path.L;
  if (!(L > 0.005) || !(vmax > 0)) return { a1:1, a2:1, vp:0, t1:0, tc:0, t3:0, d1:0, D:0.001, L:L || 0, vmax:vmax || 1 };
  var a1 = vmax / WALK_ACC, a2 = vmax / WALK_DEC, vp = vmax;
  if (vmax * WALK_ACC / 2 + vmax * WALK_DEC / 2 > L) vp = Math.sqrt(2 * L / (1 / a1 + 1 / a2));
  var t1 = vp / a1, t3 = vp / a2, d1 = vp * t1 / 2, d3 = vp * t3 / 2, tc = Math.max(0, (L - d1 - d3) / vp);
  return { a1:a1, a2:a2, vp:vp, t1:t1, tc:tc, t3:t3, d1:d1, D:t1 + tc + t3, L:L, vmax:vmax };
}
function walkD(w, u){ if (u <= 0) return 0; if (u >= w.D) return w.L; if (u < w.t1) return 0.5 * w.a1 * u * u; if (u < w.t1 + w.tc) return w.d1 + w.vp * (u - w.t1); var r = w.D - u; return Math.max(0, w.L - 0.5 * w.a2 * r * r); }
function walkV(w, u){ if (u <= 0 || u >= w.D) return 0; if (u < w.t1) return w.a1 * u; if (u < w.t1 + w.tc) return w.vp; return w.a2 * (w.D - u); }
var _lpA = new V3();
/* the leg of a trip someone is walking right now (or about to), or null */
function legOf(q){ var tr = q.trip; return tr && tr.w && (q.state === "walk" || q.state === "up") ? tr : null; }
function legAt(tr, t, out){ if (tr.carry) return carrierAt(tr.carry, walkD(tr.w, t - tr.ts), out); along(tr.path, walkD(tr.w, t - tr.ts)); return out.copy(tmpPos); }
/* earliest start (from t0, in 0.8 s steps) that keeps at least 0.5 m from every other walker */
function planLeg(p, tr, t0){
  var others = PEOPLE.filter(function(q){ return q !== p && legOf(q); }).map(legOf), ts = t0, k, u, i, best = t0, bestGap = -1;
  if (!others.length) return t0;
  /* up to 20 s of waiting; if no start is fully clear, take the one that passes the others widest */
  for (k = 0; k < 26; k++) {
    ts = t0 + k * 0.8;
    var gap = 9;
    for (u = 0.4; u < tr.w.D - 0.3 && gap >= 0.5; u += 0.25) {
      along(tr.path, walkD(tr.w, u)); _lpA.copy(tmpPos);
      for (i = 0; i < others.length; i++) {
        var o = others[i], uo = ts + u - o.ts;
        if (uo < 0 || uo > o.w.D) continue;
        along(o.path, walkD(o.w, uo));
        var d = Math.hypot(tmpPos.x - _lpA.x, tmpPos.z - _lpA.z);
        if (d < gap) gap = d;
      }
    }
    if (gap >= 0.5) return ts;
    if (gap > bestGap) { bestGap = gap; best = ts; }
  }
  return best;
}
/* set up the leg: path, speed (fixed for the whole leg) and start time */
function planWalk(p, tr, path, t0){
  tr.path = path; p.pace = paceOf(p);
  tr.w = walkPlan(path, WALK_V * (p.k || 1) * p.pace);
  tr.ts = planLeg(p, tr, t0);
}
function paceOf(p){ return (0.86 + 0.24 * (p.mood.v + 1) / 2 + 0.06 * (p.needs.energy - 0.5)) * DAY.pace * mv(p).walk; }
/* chairs roll as a function of time too: rolling out from rollOnAt toward rollTo, back home from rollOffAt */
function rollAt(p, t){
  var a = p.rollOnAt;
  if (!p.rollTo || a === undefined || a === null) return 0;
  var r0 = p.rollR0 || 0, b = p.rollOffAt, x = t < a ? a : t;
  /* a smooth push over about 2 s each way */
  var on = function(y){ return r0 + (1 - r0) * ease((y - a) / 2.2); };
  if (b === null || b === undefined || x < b) return on(x);
  var v = on(b) * (1 - ease((x - b) / 2.2));
  return v < 0.002 ? 0 : v;
}
function rollStart(p, to, t){ NAPS[p.idx] = 0; p.rollR0 = rollAt(p, t); p.rollTo = to; p.rollOnAt = t; p.rollOffAt = null; }
function rollStop(p, t){ if (p.rollTo && (p.rollOffAt === null || p.rollOffAt === undefined)) { p.rollOffAt = t; NAPS[p.idx] = 0; } }
/* where someone is at world time t (pure: the director's state plus the clock) */
var _raceO = new V3(), _raceD = new V3();
var OUT_KINDS = { meeting:1, coffee:1, lunch:1, home:1, carry:1, drill:1 }, _visV = new V3();
function posAt(p, t, out){
  out = out || new V3();
  var st = p.state, tr = p.trip;
  if (p.remote) return out.copy(p.spot || EXIT_SPOT);
  if (st === "gone" || st === "away") return out.copy(EXIT_SPOT);
  if ((st === "walk" || (st === "up" && t >= tr.ts)) && tr && tr.w) return legAt(tr, t, out);
  if ((st === "stay" || st === "visit" || st === "coffee") && tr) return out.copy(tr.path.pts[tr.path.pts.length - 1]);
  out.copy(p.seat);
  var r = rollAt(p, t);
  if (r > 0) { out.x += (p.rollTo.x - p.seat.x) * r; out.z += (p.rollTo.z - p.seat.z) * r; }
  if (p.race) { raceOff(p, t, _raceO); out.x += _raceO.x; out.z += _raceO.z; }
  if (st === "sit") { var sw = standW(p, t); if (sw > 0.001) { out.x += Math.sin(p.sitHeading) * 0.1 * sw; out.z += Math.cos(p.sitHeading) * 0.1 * sw; } }
  return out;
}
/* on the floor and visible at world time t */
function visAt(p, t){
  if (p.remote) return !onVacation(p);
  var st = p.state;
  if (st === "gone" || st === "away" || st === "coffee" || !st) return false;
  if ((st === "walk" || st === "up") && p.trip && (OUT_KINDS[p.trip.kind] || p.guest) && Math.abs(posAt(p, t, _visV).x) > 4.4) return false;
  return true;
}
/* which way the body faces (the drawing turns smoothly toward it) */
function headAt(p, t){
  var st = p.state, tr = p.trip;
  if (st === "walk" && tr && tr.w && tr.carry) return carryHeadAt(walkD(tr.w, t - tr.ts));
  if (st === "walk" && tr && tr.w) { var u = t - tr.ts; if (tr.back && u >= tr.w.D) return p.sitHeading; return along(tr.path, Math.max(0.001, Math.min(walkD(tr.w, u), tr.path.L - 0.001))); }
  if (st === "up" && tr && tr.w && t >= tr.ts) return along(tr.path, Math.max(0.001, walkD(tr.w, t - tr.ts)));
  if (st === "stay" && tr) { var sp = tr.path.pts[tr.path.pts.length - 1]; return tr.face ? Math.atan2(tr.face.x - sp.x, tr.face.z - sp.z) : along(tr.path, tr.path.L); }
  if (st === "visit" && tr && tr.target) { var vp = tr.path.pts[tr.path.pts.length - 1]; return Math.atan2(tr.target.seat.x - vp.x, tr.target.seat.z - vp.z); }
  if (st === "coffee") return 0;
  return p.sitHeading;
}
function smoothTurn(p, target, dt, rate){
  var d = target - p.heading;
  d = Math.atan2(Math.sin(d), Math.cos(d));
  p.heading += d * (1 - Math.exp(-dt * (rate || 7)));
}

/* ---------- small acts ---------- */
/* eating with a fork: about one bite every 5 s. 0 = fork in the box, 1 = fork at the mouth */
function biteLift(p, u){
  var per = 4.6 + ((p.idx || 0) % 3) * 0.5, ph = (u % per) / per, sm = function(x){ x = clamp(x, 0, 1); return x * x * (3 - 2 * x); };
  return ph < 0.18 ? 0 : ph < 0.36 ? sm((ph - 0.18) / 0.18) : ph < 0.5 ? 1 : ph < 0.66 ? 1 - sm((ph - 0.5) / 0.16) : 0;
}
function biteChew(p, u){ var per = 4.6 + ((p.idx || 0) % 3) * 0.5, ph = (u % per) / per; return ph > 0.45; }
function startAct(p, name, t, dur, target){
  p.act = { n:name, t0:t, dur:dur || rand(2.2, 4.2), target:target || null };
  NAPS[p.idx] = 0;
}
/* typing, mouse work and short pauses while someone is working: a pure function of the person and the time
   (0 pause, 1 typing, 2 mouse), so it looks the same on every screen without the director stepping it */
function workPat(p, t){
  var L = 3.1 + (p.idx % 3) * 0.6, k = Math.floor((t + p.idx * 1.37) / L), h = hmix(hmix(0x51ed, p.idx + 1), k) / 4294967296;
  return h < 0.5 ? 1 : h < 0.78 ? 2 : 0;
}

/* ---------- what people actually talk about ----------
   Every chat is a real exchange: one opens, the other answers, sometimes a third line closes it.
   Topics come from what just happened in the office, the time of day, the day of the week, the season,
   how the other person looks, and a bit of everyday life. Recent lines are not repeated. */
var LINE_GAP = 3.8;
/* team topics, each one owned by the person whose area it is.
   "tell": the owner brings it up with anyone. "ask": someone else brings it to the owner.
   Fireplaces are Stephanie, heat is Debbie, anything web is Luis, images are Olivia, events are Carla. */
var TEAM_TOPICS = [
  { own:"luis", mode:"ask", L:["Is Ember still mixing up the Sierra colors?", "Fixing it. It keeps reading an old page.", "Thanks, customers ask about that a lot."] },
  { own:"luis", mode:"ask", L:["Some old QR codes still go to dead pages.", "Send me the list, I'll find the new links.", "Sending it now."] },
  { own:"luis", mode:"tell", L:["The new Downloads pages for Cadet and Convectair are up.", "Finally! No more digging for manuals.", "I'll send you the links."] },
  { own:"luis", mode:"ask", L:["Is the Share the Warmth form back up?", "Almost. One last piece to go.", "Fingers crossed for this week."] },
  { own:"luis", mode:"tell", L:["The Revillusion pages are finally in French.", "All three versions?", "All three. US, Canada and French."] },
  { own:"luis", mode:"tell", L:["Convectair has a new Models filter.", "Opera, Apero, all grouped?", "All grouped. Much easier to browse."] },
  { own:"luis", mode:"ask", L:["Customers keep asking where their manual is.", "I'm adding the find documents tool to more pages.", "That will help a lot."] },
  { own:"luis", mode:"tell", L:["Still no test dealer account for the Hub.", "Still waiting on it?", "Of course I am."] },
  { own:"luis", mode:"ask", L:["Which pages get the most visits in French?", "The fireplaces, by far.", "Makes sense in winter."] },
  { own:"luis", mode:"ask", L:["Can you check a page for me? Something looks off.", "Send me the link.", "You're the best."] },
  { own:"stephanie", mode:"tell", L:["Someone asked for a 60 inch fireplace again.", "Big walls, big flames.", "The Ignite has them covered."] },
  { own:"stephanie", mode:"ask", L:["Which water goes in an Optimyst again?", "Distilled is the safe answer.", "Writing that down."] },
  { own:"stephanie", mode:"tell", L:["The Flame landing page needs fresh content.", "New photos would help a lot.", "Let's plan it this week."] },
  { own:"stephanie", mode:"ask", L:["Is the Vital Sense 6-3/4 or 7-1/8 inches deep?", "Depends which page you ask.", "That's the whole problem."] },
  { own:"stephanie", mode:"ask", L:["Does the Slim have 4 or 5 brightness levels?", "I counted five.", "The manual says four. Fun."] },
  { own:"stephanie", mode:"tell", L:["Another Revillusion question from a dealer.", "The 36 inch again?", "Always the 36 inch."] },
  { own:"debbie", mode:"tell", L:["Baseboard season is officially here.", "Phones ringing already?", "Nonstop."] },
  { own:"debbie", mode:"ask", L:["How many watts for a 150 square foot room?", "About 1500. Ten watts a square foot.", "Easy rule, thanks!"] },
  { own:"debbie", mode:"tell", L:["The FOR heaters finally have matching bullets.", "In English and French?", "Both. Live on the site."] },
  { own:"debbie", mode:"ask", L:["Convectair or Cadet for a bathroom?", "Depends on the space. Fan-forced heats it fastest.", "Good to know."] },
  { own:"olivia", mode:"ask", L:["Are the new lifestyle shots in?", "Uploading them now.", "Can't wait to see them."] },
  { own:"stephanieb", mode:"tell", L:["The new layouts are ready, want a look?", "Send them over!", "Sharing my screen now."] },
  { own:"stephanieb", mode:"ask", L:["Can you fit one more banner this week?", "I think so. Send me the brief.", "Thanks, no rush."] },
  { own:"olivia", mode:"tell", L:["I'm thinking of a Get Inspired gallery for the fireplaces.", "Real rooms, real installs?", "Exactly. I'll pull the best shots."] },
  { own:"olivia", mode:"tell", L:["The holiday banners are done.", "Already? They look great.", "Red and green everywhere."] },
  { own:"carla", mode:"tell", L:["The booth for the next show is booked.", "Already? That's fast.", "Crates ship in two weeks."] },
  { own:"carla", mode:"ask", L:["Which products are going to the next show?", "Still deciding. The best sellers for sure.", "Save me a spot on the booth."] },
  { own:"carla", mode:"tell", L:["Show badges are ready to pick up.", "Already? You're amazing.", "On it, as always."] },
  /* shared systems: "who" lists everyone who talks about it, any two of them can bring it up */
  /* Plytix: where every product starts, it touches the whole team */
  { who:PLYTIX_WHO, L:["Is the new product in Plytix yet?", "Added it this morning.", "Perfect, I'll check the images."] },
  { who:PLYTIX_WHO, L:["Plytix has the new picture but the page still shows the old one.", "Did the sync run last night?", "I'll check first thing tomorrow."] },
  { who:PLYTIX_WHO, L:["Who changed the titles in Plytix?", "Guilty. It's the new naming format.", "Looks much cleaner."] },
  { who:PLYTIX_WHO, L:["The Plytix import worked overnight!", "Finally. Everything showing?", "Almost everything."] },
  { who:PLYTIX_WHO, L:["Can you fill the Web Listing number in Plytix?", "The one that sets the order on the page?", "That one. Empty ones jump to the front."] },
  { who:PLYTIX_WHO, L:["Plytix again?", "Plytix always.", "It's basically our second office."] },
  { who:PLYTIX_WHO, L:["Which image slots go on the website?", "Only the Web Img ones.", "Good, I was looking at the wrong gallery."] },
  { who:PLYTIX_WHO, L:["Did you fix the specs in Plytix or on the site?", "Plytix. Always Plytix first.", "Got it, everything else follows."] },
  { who:PLYTIX_WHO, L:["How many products are still missing in Plytix?", "Fewer every week.", "We're getting there."] },
  { who:PLYTIX_WHO, L:["The French text is in Plytix now.", "With the accents?", "With the accents."] },
  /* CommerceTools: the bridge between Plytix and the websites */
  { who:PLYTIX_WHO, L:["The product came back from the sync disabled.", "Classic CommerceTools. Enable it and check the category.", "Doing it now."] },
  { who:PLYTIX_WHO, L:["Is it live in CommerceTools?", "Published, and I cleared the cache.", "Then it should be on the page."] },
  { who:PLYTIX_WHO, L:["CommerceTools kept the old picture.", "Delete it there, the new one comes from Plytix.", "On it."] },
  { who:PLYTIX_WHO, L:["Why isn't that product on the listing page?", "It lost its category in CommerceTools.", "Of course it did."] },
  /* the websites */
  { who:"all", L:["Is the French page live too?", "All three: US, Canada and French.", "Love it."] },
  { who:"all", L:["Can you send me the link to the new page?", "Sending it on Teams.", "Thanks!"] },
  { who:"all", L:["The site looks different today.", "New filter on the product listing.", "Much easier to find things."] },
  { who:"all", L:["Have you seen the Cadet site lately?", "The new menu?", "So much cleaner."] },
  { who:"all", L:["A dealer asked where to find the manuals.", "Downloads page, top menu.", "Easy. I'll send it."] },
  /* Asana: the coordinators, Olivia and Luis */
  { who:["stephanie", "debbie", "olivia", "luis"], L:["Did you see my comment in Asana?", "Just replied.", "Perfect, I'll close it."] },
  { who:["stephanie", "debbie", "olivia", "luis"], L:["Can you put that in Asana so I don't forget?", "Already there, assigned to you.", "You're fast."] },
  { who:["stephanie", "debbie", "olivia", "luis"], L:["I moved your task to done in Asana.", "Finally done!", "One less."] },
  { who:["stephanie", "debbie", "olivia", "luis"], L:["How many tasks do you have in Asana this week?", "Too many to count.", "Same here."] },
  { who:["stephanie", "debbie", "olivia", "luis"], L:["Which Asana task is the image one?", "The one with the red tag.", "Found it."] },
  { who:["stephanie", "debbie", "olivia", "luis"], L:["Asana says I have six tasks due today.", "Asana is being dramatic.", "Asana is never wrong though lol"] },
  { who:["stephanie", "debbie", "olivia", "luis"], L:["Did you add a due date to that task?", "Friday. Is that okay?", "Friday works."] },
  { who:["stephanie", "debbie", "olivia", "luis"], L:["Who's assigned to the banner task in Asana?", "Olivia, but it's waiting on photos.", "Got it, I'll leave a comment."] },
  { who:["stephanie", "debbie", "olivia", "luis"], L:["I love clearing my Asana inbox.", "Best feeling of the week.", "Until Monday lol"] },
  { who:"all", L:["Did you get the Asana notification?", "I get about fifty a day lol", "Fair. It's the one about the launch."] },
  { who:"all", L:["Can you add me as a follower on that Asana task?", "Done.", "Thanks, now I won't lose track."] },
  /* more Plytix */
  { who:PLYTIX_WHO, L:["Plytix is so slow this morning.", "Everyone's uploading at the same time.", "I'll try after lunch."] },
  { who:PLYTIX_WHO, L:["How do you bulk edit in Plytix again?", "Select them all, then Edit attributes.", "Oh, that's much faster."] },
  { who:PLYTIX_WHO, L:["The Plytix export is ready.", "Can you send me the file?", "Sending it now."] },
  { who:PLYTIX_WHO, L:["I just uploaded forty images to Plytix.", "Did you name them right?", "Of course. Hero and card."] },
  /* Outlook */
  { who:"all", L:["My inbox is out of control today.", "Mine too. Over a hundred unread.", "Let's just mark all as read lol"] },
  { who:"all", L:["Did you get my email?", "Checking now. Outlook was being weird.", "It's in your inbox, I promise."] },
  { who:"all", L:["Can you send me the meeting invite?", "Just sent it in Outlook.", "Got it, thanks."] },
  { who:"all", L:["Who keeps replying all?", "Not me!", "Every single time lol"] },
  { who:"all", L:["Outlook just crashed on me.", "Again?", "Restarting. Give me two minutes."] },
  { who:"all", L:["I set my out of office for Friday.", "Lucky you. Doing anything fun?", "Just a long weekend."] },
  { who:"all", L:["Did you see the calendar invite for Thursday?", "The one at 8 am?", "That one. Ouch."] },
  { who:"all", L:["I always forget the attachment.", "We all do.", "Sending it again, sorry lol"] },
  /* Teams */
  { who:"all", L:["Did you see my Teams message?", "Just replied.", "Perfect."] },
  { who:"all", L:["Teams keeps telling me I'm away.", "Move your mouse every five minutes lol", "That's my whole strategy."] },
  { who:"all", L:["Are you joining the call on Teams?", "Joining now.", "Camera on or off?"] },
  { who:"all", L:["Teams froze in the middle of my call.", "Classic.", "I just rejoined. Nobody noticed."] },
  { who:"all", L:["Can you share your screen on Teams?", "One sec, finding the right window.", "Take your time lol"] },
  { who:"all", L:["I put the link in the Teams chat.", "Got it.", "Let me know if it doesn't open."] },
  { who:"all", L:["You're on mute!", "Am I? Oh no.", "Happens to everyone lol"] },
  { who:"all", L:["Somebody reacted with a thumbs up to my whole message.", "That means yes, right?", "I hope so lol"] }
];
function topicFits(tp, a, b){
  if (tp.who) { if (a.guest || b.guest) return false; return tp.who === "all" || (tp.who.indexOf(a.id) >= 0 && tp.who.indexOf(b.id) >= 0); }
  return tp.mode === "tell" ? tp.own === a.id : tp.own === b.id && a.id !== tp.own; }
var OFFICE_EV = [];
/* things worth looking at: an event pulls the eyes of everyone nearby for a few seconds */
var POI = [];
function notice(pos, t, dur, w){ POI.push({ pos:pos.clone(), t1:t + dur, w:w }); if (POI.length > 8) POI.shift(); }
function yawToPos(p, pos){
  lookV.copy(pos).sub(p.root.position);
  _inv.copy(p.root.quaternion).invert();
  lookV.applyQuaternion(_inv);
  return Math.atan2(lookV.x, lookV.z);
}
function logEvent(kind, p, t){
  if (!p) return;
  if (kind === "cat" || kind === "book" || kind === "spill" || kind === "chair") {
    var ep = kind === "book" ? new V3(-2.5, 1.5, 1.8) : p.remote && p.spot ? new V3(p.spot.x, 1.5, p.spot.z) : posAt(p, t, new V3()).setY(1.0);
    notice(ep, t, kind === "spill" ? 7 : 4.5, kind === "chair" ? 0.8 : 1);
    reactTo(kind, p, t, ep);
  }
  OFFICE_EV.push({ kind:kind, p:p, t:t, used:0 });
  if (OFFICE_EV.length > 12) OFFICE_EV.shift();
}
/* lines already used today (in memory only: the world must not depend on what one browser saw before) */
/* 9 Dec (Luis): small talk renewed again and every chat is said once a day (no more same lines all the time) */
var FRESH = {"morning": [["Morning! The roads were so icy.", "I saw. I drove like a grandpa lol", "Safe is fast lol"], ["Did you see the sunrise on the way in?", "Pink sky, right? So pretty.", "Best part of the drive."], ["I made it in before eight today.", "Look at you! What happened?", "Woke up before the alarm lol"], ["Good morning! Cozy sweater.", "Thank you! It's the warmest one I own.", "Smart choice today."], ["I left the house twice this morning.", "Forgot something?", "My keys. Then my lunch lol"], ["Morning! Ready for today?", "Almost. Give me ten minutes lol", "Fair lol"], ["My car took forever to warm up.", "Mine too. The seats were ice.", "Winter mornings lol"], ["Did you scrape your windshield?", "With my credit card lol", "Classic Canadian move lol"], ["What time did you wake up?", "Six. Felt like four lol", "December mornings are so dark."], ["The parking lot was so empty.", "Everyone is still asleep lol", "Smart people lol"], ["I'm starting the day with a clean desk.", "That's a great feeling.", "It won't last, but still lol"], ["Morning! How's your week going?", "Pretty good so far!", "Love to hear it."], ["I had the best breakfast today.", "What was it?", "Pancakes. On a weekday lol"], ["Is it just me or is it extra cold in here?", "The heat is still waking up lol", "Same as me then lol"], ["I'm writing my list for the day.", "How long is it?", "Too long. Cutting it in half lol"], ["Did you hear the radio this morning?", "Only Christmas songs lol", "Every station lol"], ["Morning! Love your scarf.", "Thanks! Gift from last year.", "Still looks brand new."], ["I almost slipped in the parking lot.", "Oh no, are you okay?", "Yes! Very graceful save lol"], ["First email of the day: done.", "Only a hundred more lol", "One at a time lol"], ["I brought snacks for later.", "You're the best.", "Top drawer, help yourself."], ["Do you start with emails or tasks?", "Emails. Get them out of the way.", "Same. Then the real work."], ["The office smells like pine today.", "It's the tree by the entrance.", "Love it."], ["My alarm didn't go off this morning.", "And you're still on time?", "Barely lol"], ["Early meeting today?", "Not until ten. Peaceful morning.", "Enjoy it."], ["I wore two pairs of socks today.", "Smart.", "Lesson from last week lol"], ["Morning! Did you get some rest?", "A little. Long night of wrapping gifts.", "That's dedication lol"], ["The sky is so pretty this morning.", "Right? All pink and orange.", "Almost worth the cold."], ["I'm in a good mood today.", "Love that. Any reason?", "No reason at all lol"]], "midmorning": [["Okay, the first part of my list is done.", "Nice! How many left?", "Let's not talk about it lol"], ["Snack time already?", "It's always snack time lol", "Fair point lol"], ["Is it ten already?", "Ten fifteen lol", "Where did the morning go?"], ["Can I steal you for two minutes later?", "Sure, anytime.", "Thanks!"], ["I just found a note I wrote to myself.", "What did it say?", "Do the thing. No idea what thing lol"], ["My screen keeps going to sleep.", "Lucky screen lol", "Right? lol"], ["Did you see that email from this morning?", "Which one? There were fifty lol", "Fair lol"], ["How's your morning going?", "Busy, but good busy.", "Best kind."], ["I need a quick stretch.", "Me too. My back says hi lol", "Stretch break lol"], ["Is the printer working today?", "As far as I know!", "Good sign lol"], ["I think I finally fixed that file.", "The one from yesterday?", "That one. Victory lol"], ["Your desk looks so organized.", "I cleaned it on Friday.", "Teach me your ways lol"], ["I keep hearing jingle bells somewhere.", "Someone's phone lol", "Festive phone lol"], ["What are you working on?", "Product pages, mostly.", "Fun!"], ["I need to drink more water today.", "Same. I'll remind you.", "Deal."], ["I just sent the wrong attachment.", "Oh no. Did you fix it?", "Second email, all good lol"], ["How do you keep your inbox so clean?", "Folders. So many folders lol", "Impressive lol"], ["I can't find my favourite pen.", "Blue one?", "Yes! Found it. Behind my ear lol"], ["Is it warm enough for you?", "Perfect now.", "Good."], ["Can you believe it's already December?", "This year flew by.", "So fast."], ["I just finished a call that went great.", "Love that!", "Small wins lol"], ["Quick question for you later.", "Sure, whenever.", "Thanks!"], ["I'm craving something sweet.", "There are candy canes by the entrance.", "On my way lol"], ["Are you in the zone right now?", "Kind of! Ask me in ten.", "Got it."], ["I like the music in here today.", "Someone has a great playlist.", "Agreed."]], "lunch": [["Soup weather today.", "So much soup weather.", "Soup for lunch then."], ["What did you bring today?", "Chili from last night.", "Smells amazing."], ["Anyone want to split a pizza?", "Always.", "I'll order."], ["I'm trying a new sandwich place.", "Tell me if it's good.", "Will do."], ["My lunch is a little sad today.", "What is it?", "Crackers and cheese lol"], ["Do you want half of my salad?", "Are you sure?", "I made way too much."], ["I'm eating outside today.", "In this cold?", "In my car with the heat on lol"], ["Lunch break already?", "Finally.", "I'm starving."], ["What's the best lunch you ever had here?", "That Thai place last summer.", "Oh, good one."], ["I brought cookies for dessert.", "Sharing?", "Of course!"], ["Do you ever eat the same lunch every day?", "All week, sometimes lol", "Efficient lol"], ["I'm going for a quick walk after eating.", "Want company?", "Sure! Grab your coat."], ["Who wants to try my homemade bread?", "Me!", "Coming right up."], ["Hot lunch or cold lunch today?", "Hot. Definitely hot.", "Same."], ["I forgot my fork.", "There are spare ones in the drawer.", "Saved lol"], ["This is the best part of my day.", "Lunch?", "Always lol"], ["Do you know a good burger place nearby?", "The one on the corner.", "Thanks!"], ["I ate my lunch at ten lol", "Second breakfast?", "Exactly lol"], ["My leftovers are better than the first night.", "Leftovers always are.", "So true."], ["Do you want to come to the food court?", "Sure! Five minutes?", "Perfect."], ["I'm saving room for the party food.", "Smart.", "Very smart lol"], ["I tried to cook something new last night.", "How did it go?", "Edible lol"], ["Lunch at the desk again?", "Just today.", "Take a little break at least."], ["Is the microwave free?", "Just finished, all yours.", "Thanks!"], ["That smells so good.", "Curry from home.", "I'm jealous."]], "slump": [["The afternoon is going slow.", "So slow.", "We'll get there."], ["I need a little walk.", "Same. Kitchen and back?", "Let's go."], ["My eyes need a break from the screen.", "Look out the window for a bit.", "Good idea."], ["Is it two already?", "Two thirty lol", "Even better."], ["I keep yawning.", "It's contagious, stop lol", "Sorry lol"], ["Want a candy cane?", "Yes please!", "Here you go."], ["Anyone else feeling sleepy?", "So sleepy.", "It's the cozy heat lol"], ["I need some music to wake up.", "Something upbeat.", "Good call."], ["Can you check something for me?", "Sure, send it.", "Thanks!"], ["I think I need a snack.", "Top drawer.", "You're the best."], ["Let's do a quick stretch.", "Arms up!", "Much better."], ["Okay, focus time.", "Good luck lol", "I need it lol"], ["I just read the same line four times.", "Take five minutes.", "Good idea."], ["The light outside is already changing.", "December lol", "So early."], ["How's the afternoon treating you?", "Slowly but nicely.", "Same."], ["This chair is too comfy for this hour.", "Danger zone lol", "Stay strong lol"], ["I'm on my second wind.", "Teach me lol", "Snacks lol"], ["Want to go get some fresh air?", "Five minutes, yes.", "Meet you at the door."], ["I'm making a cup of something warm.", "Good idea.", "Want one?"], ["What's left on your list?", "Two things.", "Almost there."], ["Do you hear that? Total quiet.", "Everyone is focused.", "Or asleep lol"], ["My brain is on low battery.", "Recharge with a snack.", "Smart."], ["I'm counting the minutes lol", "Me too, a little lol", "Shh lol"], ["Is it warm in here?", "Very cozy.", "Too cozy lol"], ["I'm reorganizing my desktop icons.", "Productive break lol", "Very lol"]], "afternoon": [["Almost done with my big task.", "Nice! So close.", "Last push."], ["I just crossed off three things.", "Look at you go!", "Feels great."], ["Good afternoon so far?", "Pretty good! You?", "Same."], ["Can you look at this real quick?", "Sure, show me.", "Thanks!"], ["I finally replied to everyone.", "Inbox zero?", "Almost zero lol"], ["How did your meeting go?", "Short and sweet.", "Best kind."], ["Do you want to sync tomorrow morning?", "Sure, first thing.", "Perfect."], ["The afternoon went fast today.", "Busy days go fast.", "True."], ["I'm planning my tomorrow already.", "So organized.", "Trying lol"], ["Did you save your work?", "Twice. Just in case.", "Smart."], ["I love when a plan comes together.", "Great feeling.", "The best."], ["Anyone have a spare charger?", "Here you go.", "Thank you!"], ["I'm on a roll this afternoon.", "Don't stop now!", "Not stopping lol"], ["That was a good day of work.", "Agreed.", "We earned the evening."], ["How's your list looking?", "Much shorter.", "Love that."], ["Thanks for the help earlier.", "Anytime!", "You're the best."], ["Look how dark it is already.", "And it's not even four.", "Winter lol"], ["I'm finishing one last email.", "The last one is always the longest lol", "So true."], ["Ready for tomorrow?", "Almost.", "Same."], ["I just got good news on my project.", "Yay! What happened?", "Approved, all of it."], ["Want a cookie? Last ones.", "Yes please.", "Here."], ["Do you need anything before I leave?", "I'm good, thank you.", "Okay!"], ["This week is going well.", "Knock on wood lol", "Knocking lol"], ["I finally fixed that thing.", "Which thing?", "The thing from Monday lol"], ["My desk is clean again.", "Wow.", "For five minutes lol"]], "home": [["Packing up soon.", "Same here.", "Long day."], ["Drive safe tonight.", "You too!", "Roads might be icy."], ["What's the plan for tonight?", "Wrapping gifts.", "Fun!"], ["Dinner ideas?", "Soup and bread.", "Perfect for tonight."], ["See you tomorrow!", "See you!", "Have a good night."], ["Gym tonight?", "Maybe a walk instead.", "Also great."], ["Tonight I'm doing nothing at all.", "Perfect plan.", "The best plan."], ["Any good movie for tonight?", "A Christmas classic.", "Good choice."], ["My couch is calling me.", "Mine too lol", "Answer it lol"], ["Is it snowing yet?", "Not yet.", "Maybe tonight."], ["Do you want to walk out together?", "Sure, two minutes.", "I'll wait."], ["Big plans for tomorrow?", "Same as today lol", "Classic."], ["Today went by so fast.", "Busy days do.", "True."], ["I need to stop at the store on the way home.", "Busy store this time of year.", "Wish me luck lol"], ["Bringing work home tonight?", "Nope. Not tonight.", "Good."], ["Don't forget your scarf.", "Thank you! I always do lol", "I know lol"], ["Last email sent.", "Freedom lol", "Finally."], ["Good work today.", "You too!", "Team effort."], ["I'm cooking something warm tonight.", "What?", "Stew. All night smell lol"], ["Tomorrow is another day.", "A good one, hopefully.", "It will be."], ["Lights off on my screen.", "Same here.", "Done for today."], ["Bundle up, it's cold out.", "Two layers already.", "Good."], ["See you in the morning.", "Bright and early.", "Not too early lol"], ["I'm leaving right on time today.", "Love that.", "Rare but nice."], ["The parking lot will be a skating rink.", "Walk slow.", "Penguin walk lol"]], "any": [["Do you like the new decorations?", "Love them. So festive.", "The garlands are my favourite."], ["What are you reading these days?", "A mystery novel. So good.", "Lend it to me after?"], ["Did you try that new bakery?", "Yes! The croissants are amazing.", "Going this weekend."], ["Have you seen the snowman by the entrance?", "So cute.", "He needs a name."], ["I started learning to knit.", "That's so cool!", "Only scarves so far lol"], ["Do you play any board games?", "We do game night on Fridays.", "Fun!"], ["What was your favourite subject in school?", "Art, always.", "Makes sense."], ["Do you like puzzles?", "I love them.", "Me too. A thousand pieces lol"], ["I'm trying a new recipe this weekend.", "What is it?", "Lasagna from scratch."], ["If you could live anywhere, where?", "By the ocean.", "Same."], ["Do you sing in the car?", "All the time lol", "Same lol"], ["What's your go to comfort food?", "Mac and cheese.", "Classic."], ["I organized my closet this weekend.", "How did it feel?", "Amazing. Very calm lol"], ["Morning person or night person?", "Night, for sure.", "Morning for me."], ["Do you have a favourite holiday song?", "Anything from the old classics.", "Same."], ["I bought a new plant for my desk.", "Which one?", "A tiny cactus. Low effort lol"], ["What's the best gift you ever got?", "A handwritten letter.", "That's so nice."], ["Do you like snow?", "For the first week lol", "Then spring please lol"], ["I tried skating last weekend.", "How was it?", "Lots of holding the wall lol"], ["Do you have a favourite candle scent?", "Vanilla.", "Cinnamon for me."], ["I'm taking a pottery class.", "That's amazing.", "Very messy lol"], ["What did you want to be as a kid?", "An astronaut.", "Me too!"], ["I need a new show to watch.", "Try a cooking one.", "Good idea."], ["Are you a planner or spontaneous?", "Planner. Lists for everything.", "Same lol"], ["I finally fixed the light in my kitchen.", "By yourself?", "With a video lol"], ["Sweet or salty snacks?", "Both, always.", "Correct answer."], ["Have you ever been to Niagara in winter?", "Yes! The lights are beautiful.", "On my list."], ["My favourite sound is rain on the window.", "So relaxing.", "Perfect for reading."], ["I'm learning a new language.", "Which one?", "Italian. Ciao lol"], ["Do you like hot chocolate?", "With marshmallows, yes.", "The only way."], ["What's the best part of winter?", "Cozy nights.", "Agreed."], ["I'm making a photo album of the year.", "Love that.", "So many memories."], ["Mountains or beach?", "Beach.", "Mountains for me."], ["I tried to bake bread. Twice.", "And?", "Second time was perfect."], ["Do you have a favourite mug?", "The big one from home.", "Big mugs are the best."], ["What's something that made you smile today?", "A funny message from a friend.", "Love that."], ["Have you ever built a snowman?", "Every winter as a kid.", "Best memories."], ["I love the lights on the tree in here.", "So warm.", "Makes the office cozy."], ["Do you listen to podcasts?", "Every morning.", "Send me your favourite."], ["I'm trying to read more this year.", "How many so far?", "Twelve!"], ["Best season of the year?", "Fall, for the colours.", "Good answer."], ["I want to learn to cook Indian food.", "There's a great class in town.", "Send me the link!"], ["Do you remember your first job?", "Ice cream shop.", "Dream job lol"], ["I'm saving for a trip next year.", "Where to?", "Somewhere warm."], ["Do you like crosswords?", "The easy ones lol", "Same lol"], ["I'm thinking of getting a new phone.", "What's wrong with yours?", "The battery lasts an hour lol"], ["Do you have plans for New Year's?", "A quiet night in.", "Sounds perfect."], ["What's your favourite pizza?", "Plain cheese. Simple.", "Respect."], ["I found my old photos from school.", "Any good ones?", "So many bad haircuts lol"], ["This office is so cozy in December.", "The best time of year here.", "Agreed."]], "xmas": [["Have you started wrapping gifts?", "Last night, three of them.", "Only fifty to go lol"], ["What's on your wish list this year?", "Cozy socks. Always socks.", "Classic."], ["Do you open gifts on Christmas Eve or morning?", "Morning, with pancakes.", "Perfect tradition."], ["Did you see the lights on King Street?", "So pretty.", "We should go one night."], ["Are you making cookies this year?", "Gingerbread, of course.", "Save me one lol"], ["What's the best holiday movie?", "Home Alone. Every year.", "Can't argue with that."], ["Do you do a Secret Santa with family?", "Yes! So much fun.", "Same here."], ["When do you put the tree up?", "First weekend of December.", "Right on time."], ["Who's hosting Christmas dinner?", "My sister this year.", "Lucky you."], ["Do you like holiday sweaters?", "I love the cozy ones.", "Me too."], ["I finished my shopping!", "All of it?", "Almost all lol"], ["What's your favourite holiday food?", "Stuffing. All the stuffing.", "Great choice."], ["Are you travelling for the break?", "Driving to see family.", "Safe travels."], ["Did you send holiday cards this year?", "A few.", "So nice."], ["The decorations in here look amazing.", "Someone worked hard.", "So festive."], ["How many days until the break?", "Too many lol", "Soon though."], ["What's a tradition you love?", "Hot chocolate after skating.", "Love that."], ["Real tree or fake tree?", "Real. The smell!", "Same."], ["Have you watched any holiday baking shows?", "All of them lol", "Same lol"], ["I'm going to a holiday market this weekend.", "Which one?", "The one downtown."], ["What's the best gift you ever gave?", "A photo book for my mom.", "So sweet."], ["Do you leave cookies for Santa?", "Every year lol", "Of course lol"], ["Have you heard the new holiday songs?", "I only like the old ones.", "Same."], ["Do you decorate the outside of your house?", "Just a wreath.", "Classic."], ["Are you excited for the office party?", "So excited.", "Same!"], ["What do you do on Boxing Day?", "Sleep and leftovers.", "Perfect."], ["Do you make a gingerbread house?", "Every year. It always falls lol", "Still counts lol"], ["My street has the best lights this year.", "Send a picture!", "Will do."], ["What's your plan for the last day before the break?", "Finish everything lol", "Good luck lol"], ["Do you like eggnog?", "One glass a year.", "Same."], ["I'm making a list of holiday movies.", "Add Elf.", "Already on it."], ["Have you wrapped anything badly yet?", "Everything lol", "Gift bags exist lol"], ["Snow for Christmas, yes or no?", "Yes, just for the day lol", "Same lol"], ["What's in your stocking usually?", "Chocolate and socks.", "Perfect."], ["The tree by the entrance looks so good.", "Every day there's a new ornament.", "Love it."], ["Are you doing anything for New Year's?", "Staying in, probably.", "Cozy plan."], ["Holiday playlist on?", "Since November lol", "No shame lol"], ["I love the office in December.", "So festive.", "Best month here."]]};
var FRESH_USED = {};
var CHAT_RECENT = [], WATCHN = { n:0, used:{} };
function saidKey(k){
  if (/^watch\d/.test(k)) { WATCHN.n++; WATCHN.used[k.slice(5)] = 1; if (DAY.h < 13) WATCHN.am = (WATCHN.am || 0) + 1; else WATCHN.pm = (WATCHN.pm || 0) + 1; }
  if (/^rklast/.test(k)) WATCHN.last = 1;
  if (k.indexOf("fr:") === 0) FRESH_USED[k] = dayKey();
  CHAT_RECENT.push(k); if (CHAT_RECENT.length > 60) CHAT_RECENT.shift();
}
function chatter(a, b, t, casualOnly){
  var C = [];
  /* 3 Dec (Luis): the basic chats got repetitive. A line can be an array of variants, one is picked each time */
  function add(w, key, lines, vq){ if (CHAT_RECENT.indexOf(key) < 0) C.push({ w:w, key:key, lines:lines.map(function(x){ return Array.isArray(x) ? choose(x) : x; }), vq:vq }); }
  var bd = drinkOf(b), ad = drinkOf(a);
  /* the outfit of the day gets noticed (not on the usual days) */
  if (!a.remote && !b.remote && !a.guest && !b.guest && REAL_MODELS[b.model] && REAL_MODELS[b.model].tint) {
    var lk = dayLook(b);
    if (!lk.usual) {
      var FIT_LINE = { neutral:"Love the outfit today!", earthy:"That color looks great on you.", cool:"Nice shirt! Is it new?", bold:"Ooh, bold color today!", soft:"That color is so nice on you.",
        smart:"Look at you, all dressed up! Big meeting?", black:"All black today. Very chic.", denim:"Nice jeans! Casual day?", knit:"Love that sweater!", forest:"That green looks great on you.", navy:"Cozy sweater! Where's it from?", plum:"Love that color on you." };
      var FIT_BACK = lk.name === "smart" ? ["Ha, no meeting. Just felt like it.", "Thank you! Dressing for the job I want lol"] : ["Thank you!! It's new.", "Aw thanks! Found it on sale.", "Thanks! I almost didn't wear it.", "Haha thanks, it's my favorite."];
      add(1.3, "fit" + b.id + dayKey(), [FIT_LINE[lk.name] || "Love the outfit today!", choose(FIT_BACK), choose(["It really suits you.", "Totally works.", "I need one."])]);
    }
  }

  /* 0. a visitor always comes with a reason */
  var GV = {
    nolan:[["Got a minute? Let's talk about the next event.", "Sure. Booth is booked, Carla is on it.", "Great. What's the plan for the launch?"],
      ["How are we looking for this quarter?", "Good. Fireplaces are carrying us.", "Love to hear it. Keep it going."],
      ["Quick check in on priorities.", "Pull up a chair.", "Two things this week, then we talk next week."]],
    elena:{ stephanie:[["The new specs for the Ignite are final.", "Finally! Send them over.", "In your inbox now."],
        ["Dealers keep asking about the Optimyst water again.", "Distilled, always distilled.", "Let's put it on the page, big."],
        ["Can you check the flame photos with me?", "Sure, which ones?", "The new Revillusion set."]],
      luis:[["Can we update the Optimyst page this week?", "Send me the changes and I'll push them.", "You're the best."],
        ["The new fireplace needs a product page.", "Specs and photos and I'm on it.", "Coming today."],
        ["Is the spec table right on the Ignite page?", "Let me check. Which size?", "The 60 inch."]] },
    tessa:{ erica:[["Got a minute for the heating plan?", "Always. Sit down.", "Baseboards are ahead this year."]],
      luis:[["A heater page shows the wrong wattage.", "Which one? I'll fix it now.", "The 1500 watt baseboard."],
        ["Can we add the new heat specs to the site?", "Send them over, I'll load them.", "Thanks, that was fast."]] },
    hana:[["Hi! Quick sync?", "Sure, what's up?", "Just two things, I promise."], ["Do you have five minutes?", "For you, yes.", "I'll be quick."]],
    itsam:[["Everything working okay over here?", "All good today, thanks!", "Great. Call me if it acts up."]],
    grant:[["Hey. The truck comes Thursday.", "Good to know, thanks.", "Thought you'd want to hear it from me."], ["Quick heads up, stock is looking good.", "That's the best news all week.", "Don't jinx it."]]
  };
  if (GV[a.id]) { var gs = GV[a.id], gl = choose(Array.isArray(gs) ? gs : (gs[b.id] || gs[Object.keys(gs)[0]])); saidKey("g" + a.id + Math.floor(R() * 3)); return gl.slice(); }

  /* 1. things that just happened */
  OFFICE_EV.forEach(function(e, i){
    if (t - e.t > 240 || e.used > 1) return;
    var X = e.p, xn = X.name, mine = X === a, theirs = X === b, key = "ev" + i + e.t.toFixed(0), go = { w:4, ev:e };
    var L = null;
    if (e.kind === "spill") L = mine ? ["I just knocked my " + drinkOf(a) + " all over the desk.", "Classic. Need paper towels?", "Already on it. Keyboard survived."]
      : theirs ? ["How's the desk after the spill?", "Sticky. Very sticky.", "At least it wasn't the laptop."]
      : ["Did you see " + xn + " spill the " + drinkOf(X) + "?", "Poor " + xn + ". Is the keyboard okay?", "Seems fine. The desk, not so much."];
    else if (e.kind === "cat") L = ["Did you see " + xn + "'s cat on the call?", "So cute! Best part of the call.", "Made my whole morning."];
    else if (e.kind === "chair") L = mine ? ["Please tell me nobody saw my chair move.", "Everybody saw it.", "Great. Just great."]
      : ["" + xn + " almost went over on that chair.", "I saw that! Smooth save though.", "Ten out of ten landing."];
    else if (e.kind === "lunch" && mine) L = ["Back from lunch. I'm so full.", "Where did you go?", "The usual spot. Never disappoints."];
    else if (e.kind === "book") L = ["That shelf dropped a book again.", "Someone should fix that shelf.", "Someone. Not me."];
    else if (e.kind === "guest" && !mine && !theirs) L = ["Was that " + xn + " just now?", "Yep, dropped by to say hi.", "Always nice when " + xn + " stops by."];
    else if (e.kind === "coffee" && !mine && !theirs) L = [xn + " just made a " + drinkOf(X) + " run.", "Smart move. I need one too.", "Next round is on " + xn + "."];
    else if (e.kind === "coffee" && mine) L = ["Fresh " + ad + ". Feeling human again.", "Lucky. I still need mine.", "The pot is still warm, go!"];
    else if (e.kind === "longmeeting" && !mine) L = ["That meeting " + xn + " was in ran long.", "They always do on " + DAY.wdName + "s.", "Hope there were snacks at least."];
    else if (e.kind === "meeting" && theirs) L = ["How did the meeting go?", "Good, actually. Short, too.", "A short meeting? Write that down."];
    if (L && CHAT_RECENT.indexOf(key) < 0) C.push({ w:go.w, key:key, lines:L, ev:e });
  });

  /* Dec 7 episode: most desk chats today are about the mystery cake (Luis: the topic has to be obvious all day) */
  if (EP.id === "cake" && EP.day === dayKey() && !a.remote && !b.remote && !a.guest && !b.guest && DAY.h >= 8.4 && DAY.h < 16.6) {
    if (!EP.reveal) {
      if (a.id !== "allyson" && b.id !== "allyson") {
        add(4, "ck1", [["Any news on the cake?", "Did anyone claim the cake yet?", "Still no note on the cake?"], ["Nothing. Still a mystery.", "Not yet. Nobody knows.", "No note, no name, nothing."], ["This is killing me lol", "Someone has to know!", "Best mystery of the year lol"]]);
        add(4, "ck2", [["Who do you think brought the cake?", "My theory: a client sent the cake.", "I think the cake is for a birthday."], ["Honestly? No idea.", "Could be! But whose?", "Then where's the card?"], ["We'll find out eventually.", "The plot thickens lol", "Detective mode on lol"]]);
        add(3.5, "ck3", [["Have you tried the cake?", "Did you take a piece of the cake?", "Be honest. Have you had cake today?"], ["Me? No! Have you?", "Not me. It's not ours!", "Nope. I'm being good."], ["No! lol", "Same lol", "Me too. Very good lol"]]);
        add(3.5, "ck4", [["The cake looks smaller than this morning.", "Is the cake shrinking?", "I swear there was more cake before."], ["It's the angle.", "Really? I hadn't noticed lol", "Must be your imagination lol"], ["Sure, the angle lol", "Hmm lol", "If you say so lol"]]);
        add(3, "ck5", [["I keep walking past that cake.", "That cake keeps calling my name.", "I can see the cake from here."], ["Stay strong lol", "Don't look at it lol", "Same. It's right by the printers."], ["Trying my best lol", "Too late, I looked lol", "Every single print lol"]]);
        add(3, "ck6", [["Should we ask Erica about the cake?", "Maybe Allyson knows whose cake it is.", "Should someone send an email about the cake?"], ["She's in meetings all day.", "Good idea. Later though.", "Subject line: is this your cake? lol"], ["Later then.", "Let's wait a bit.", "I'd read that email lol"]]);
      }
    } else {
      add(4, "ck7", [["So the cake was Allyson's all along!", "I can't believe the cake was for us.", "Allyson brought the cake for everyone!"], ["The whole day lol", "And we were scared to touch it lol", "And nobody asked her lol"], ["Best cake ever.", "Next time we ask first lol", "Lesson learned lol"]]);
      add(3, "ck8", [["Did you get a slice before it was gone?", "Was the cake good?", "That cake was amazing."], ["Maybe a tiny one lol", "So good. Chocolate and roses.", "I may have had one lol"], ["Same here lol", "Everyone had one lol", "Me too lol"]]);
    }
  }
  /* Dec 8 episode: most desk chats today are about the empty coffee machine */
  if (EP.id === "coffee" && EP.day === dayKey() && !a.remote && !b.remote && !a.guest && !b.guest && DAY.h >= 8.2 && DAY.h < 16.6) {
    if (!EP.reveal) {
      add(1.5, "cf1", [["Any news on the coffee machine?", "Is the coffee machine working yet?", "Did anyone fix the coffee?"], ["Still empty.", "Not yet. Still beeping.", "Nobody knows how lol"], ["Long day lol", "We'll survive lol", "Somebody has to know!"]]);
      add(1.5, "cf2", [["Did you get a coffee this morning?", "Have you had any coffee today?", "Be honest, how many tries at the machine?"], ["Hot water. Just hot water.", "Not a single one.", "Four. Zero coffees lol"], ["Same here lol", "We're all in this together lol", "Classic lol"]]);
      add(1.3, "cf3", [["Who changed the cartridge last time?", "Do we have a manual for the coffee machine?", "Is there a video on how to change it?"], ["Nobody remembers.", "Somewhere in a drawer lol", "Debbie is looking into it."], ["Of course lol", "Classic lol", "Go Debbie lol"]]);
      add(1.3, "cf4", [["I opened the little door on the machine.", "I tried the cartridge every possible way.", "I read the drawing on the side three times."], ["And?", "Did it click?", "Any luck?"], ["Nothing lol", "Not even a little lol", "The machine won lol"]]);
      add(1.2, "cf5", [["My cup is still empty on my desk.", "I keep picking up my cup and it's empty.", "I've been staring at my empty mug lol"], ["Mine too lol", "Hopeful little cups lol", "Same lol"], ["One day lol", "Soon, maybe lol", "Stay strong lol"]]);
      add(1.2, "cf6", [["Should someone go buy coffee for everyone?", "Tea is fine, right?", "Is it okay to have tea instead?"], ["Carla is taking orders lol", "Tea is not the same lol", "Desperate times lol"], ["A hero lol", "I know lol", "Very desperate lol"]]);
    } else {
      add(1.5, "cf7", [["Coffee is back!", "Debbie fixed the coffee machine!", "Did you hear? It was one button."], ["Finally lol", "One button at the back lol", "All day for one button lol"], ["Best news of the day lol", "Debbie is the hero lol", "Never again lol"]]);
      add(1.2, "cf8", [["Did you see that line for coffee?", "How many coffees since it got fixed?", "We need a note on that machine."], ["Biggest line of the year lol", "Two. Making up for lost time lol", "Push the button at the back lol"], ["Worth it lol", "Same lol", "With a big arrow lol"]]);
    }
  }
  /* Dec 10 episode: desk chats about the printer being down again */
  if (EP.id === "printer2" && EP.day === dayKey() && !a.remote && !b.remote && !a.guest && !b.guest && DAY.h >= 8.2 && DAY.h < 16.6) {
    if (!EP.flood) {
      add(2, "pr1", [["Is the printer down again?", "Did you see the printer? Orange again.", "Any news on the printer?"], ["Again lol", "Same as last week lol", "Still orange lol"], ["Classic lol", "Poor Carla lol", "Somebody call Sam lol"]]);
      add(1.6, "pr2", [["I walked to the printer for nothing.", "I sent a page this morning.", "I tried the printer again."], ["Anything?", "And?", "Any luck?"], ["Nothing lol", "Still inside lol", "It blinked at me lol"]]);
      add(1.6, "pr3", [["Didn't Sam fix it last week?", "Do you think it's the same problem?", "Why does it always break on a Thursday?"], ["It lasted a week lol", "Same light, same problem lol", "It hates Thursdays lol"], ["True lol", "Classic lol", "Relatable lol"]]);
      add(1.5, "pr5", [["Carla really needs those certificates.", "Did Carla get anything printed?", "How is Carla holding up?"], ["Not a single page lol", "Not yet lol", "She's very calm lol"], ["Poor Carla lol", "Soon lol", "Hero lol"]]);
    } else {
      add(3, "pr4", [["The printer works again!", "Did you hear what it printed?", "Carla got her certificates!"], ["And last week's brochures lol", "Two hundred brochures, again lol", "At the very bottom lol"], ["Classic lol", "Of course lol", "Happy ending lol"]]);
    }
  }
  /* Dec 9 episode: desk chats about Olivia's lost blue mug */
  if (EP.id === "mug" && EP.day === dayKey() && !a.remote && !b.remote && !a.guest && !b.guest && DAY.h >= 8.2 && DAY.h < 16.6) {
    if (!EP.reveal) {
      if (a.id !== "olivia" && b.id !== "olivia") add(2, "mg1", [["Any news on Olivia's mug?", "Did someone find the blue mug?", "Is the mug still missing?"], ["Still missing.", "Not yet.", "Nobody has seen it lol"], ["It'll turn up lol", "Poor mug lol", "Somebody has to know!"]]);
      add(1.6, "mg2", [["I checked my desk for the mug.", "I looked in the cabinets for Olivia.", "I even checked behind the coffee machine."], ["Anything?", "And?", "Any luck?"], ["Nothing lol", "Only my own mugs lol", "Just spoons lol"]]);
      if (b.id === "olivia") add(1.5, "mg5", [["Olivia, did you find your mug yet?", "Want me to help look for the mug?", "Did you check the cabinets for your mug?"], ["Not yet!", "Yes please lol", "Twice lol"], ["We'll find it lol", "On it lol", "It's somewhere lol"]]);
      if (a.id !== "olivia" && b.id !== "olivia") add(1.4, "mg6", [["Is Olivia still using a paper cup?", "I saw Olivia's paper cup lol", "Poor Olivia, no mug today."], ["Since this morning lol", "It's not the same lol", "Until we find it lol"], ["Let's find that mug lol", "We'll fix it lol", "Soon lol"]]);
      add(1.6, "mg3", [["Where do mugs even go?", "Do you think someone took it by mistake?", "Could it be in the meeting room?"], ["Same place as socks lol", "Maybe. It's a nice mug lol", "Olivia checked already lol"], ["True lol", "Classic lol", "Mystery lol"]]);
    } else {
      add(3, "mg4", [["The mug was in the dishwasher!", "Did you hear where the mug was?", "Olivia found her mug!"], ["The one place nobody looked lol", "In the dishwasher lol", "Finally lol"], ["Classic lol", "Of course lol", "Happy ending lol"]]);
    }
  }
  /* 2. the time of day */
  var k = DAY.key, BD = cap(bd), COLD = simWx(WT()).temp !== null && simWx(WT()).temp <= 5;
  /* 8 Dec (Luis): every base line renewed, the old ones had been seen too many times */
  /* 9 Dec: a fresh chat for the time of day, the season and everyday life, never twice in a day */
  function fresh(pool, w, n){ var L = FRESH[pool] || [], dk0 = dayKey(), idx = []; for (var q = 0; q < L.length; q++) if (FRESH_USED["fr:" + pool + q] !== dk0) idx.push(q);
    for (var m = 0; m < n && idx.length; m++) { var z = idx.splice(Math.floor(R() * idx.length), 1)[0]; add(w, "fr:" + pool + z, L[z]); } }
  fresh(DAY.homeSoon ? "home" : (k === "early" || k === "morning") ? "morning" : k, 2.2, 2);
  fresh("any", 1.3, 2);
  if (SEASON === "christmas") fresh("xmas", 1.5, 1);

  /* 3. the day of the week */
  if (DAY.wd === 1) { add(2.0, "d1", [["How was your weekend?", "Do anything fun this weekend?", "Good weekend?"], ["Christmas shopping, all of it.", "Very lazy. Perfect.", "Family dinner. So much food."], ["Busy one lol", "The best kind.", "Love that."]]); add(1.6, "d2", [["Monday again, huh?", "Mondays are always long.", "Is it Friday yet?"], ["Fastest weekend ever lol", "Coffee will fix it.", "Four more days lol"], ["Every week lol", "Hopefully lol", "We can do it."]]); }
  if (DAY.wd === 2) add(1.5, "d7", [["Tuesday already feels busy.", "Is it only Tuesday?", "Tuesday is the new Monday."], ["Somehow, yes lol", "Only Tuesday lol", "Monday part two lol"], ["Hang in there.", "Long week lol", "True lol"]]);
  if (DAY.wd === 3) add(1.6, "d3", [["Halfway through the week!", "Wednesday already.", "Middle of the week."], ["Downhill from here.", "Time flies.", "We made it."], ["Let's go.", "So true.", "Friday is coming."]]);
  if (DAY.wd === 4) add(1.8, "d4", [["Is it really Thursday?", "One more day after today.", "This week went fast."], ["Almost Friday lol", "So close.", "Somehow, yes."], ["We got this.", "I can feel it.", "Nice."]]);
  if (DAY.fri) { add(2.2, "d5", [["Plans for the weekend?", "What are you doing this weekend?", "Big weekend?"], ["Decorating the house.", "Hockey on Saturday.", "Nothing, and I can't wait lol"], ["Fun!", "Go team!", "Perfect plan."]]); add(1.6, "d6", [["Happy Friday!", "We made it to Friday.", "Friday, finally."], ["Best day of the week.", "Finally lol", "Let's finish strong."], ["Agreed.", "So true lol", "Let's go."]]); }

  /* 4. the season and the weather */
  /* what is really happening outside right now */
  /* news going round the office: whoever knows tells whoever doesn't yet. It grows a little with every retelling */
  NEWS.forEach(function(nw){
    if (worldDate().getTime() > nw.until || !knowsNews(a, nw.id) || knowsNews(b, nw.id) || a.guest || b.guest || a.remote) return;
    var nk = "nw" + nw.id + b.id; if (CHAT_RECENT.indexOf(nk) < 0) {
      var hop = (KNOW[nw.id] || []).indexOf(a.id), NL = nw.lines.slice(), src = KNOWFROM[nw.id] && BY[KNOWFROM[nw.id][a.id]];
      if (nw.drift && hop > 0) NL[0] = nw.drift[Math.min(hop, nw.drift.length) - 1];
      if (src && hop > 0) NL[2] = choose(["At least that's what " + src.name + " told me.", src.name + " said so, anyway lol", "Don't quote me. Ask " + src.name + "."]);
      C.push({ w:3, key:nk, lines:NL, learn:[b, nw.id, a] });
    }
  });
  /* the news of the day: Carla, Erica, Olivia, Stephanie and Debbie bring it up in equal turns (each chat has its
     teller; 10 minutes after it opened any of the five can). Luis and Allyson never start it, others tell them */
  /* 3 Dec (Luis): the news has to be talked about a lot. A due story beats every other topic, and after 2 minutes
     anyone in the office (not Luis or Allyson) can bring it up */
  if (!a.guest && !b.guest && a.id !== "luis" && a.id !== "allyson") wnewsDue(t).forEach(function(d){
    if ((d.teller === a.id || t >= d.open + 120) && (chatter.room || 0) >= d.lines.length) C.push({ w:1000, key:"wn" + d.wk, lines:d.lines, wn:d.wk });
  });
  /* 10 Dec (Luis): Steph and Debbie talk with Luis about the work they sent him in Asana: thanks, follow ups, the
     products they share. Each one once a day */
  if ((a.id === "stephanie" || a.id === "debbie") && b.id === "luis" && !a.remote) (function(L){
    var k = Math.floor(R() * L.length); add(1.5, "asn" + a.id + k, L[k]);
  })(a.id === "stephanie" ? [
    ["Gracias for the Key Differences deck! Sales loved it.", "Nice! It's on the site now too.", "You're the best."],
    ["Did you see the Flame Connect versus Glen Dimplex app page?", "Yes, it's live. Does it read okay?", "Perfect, that's exactly what I needed."],
    ["The Nova 3 part specs are live? So fast!", "All three locales, US, CA and FR.", "Gracias! I'll tell the reps."],
    ["I have one more for you, the Vital Essence sell sheets.", "Send them over, I'll add them today.", "Already in Asana lol"],
    ["How did the Comfort$aver page update go?", "Working on it, I'll ping you when it's ready.", "No rush. Well... a little rush lol"],
    ["The Mapleton page looks so good now.", "The new images made a big difference.", "Olivia did magic with those."],
    ["Can we look at the For Professionals page this week?", "Yes, I'll put it on my list.", "Gracias! Builders keep asking for it."],
    ["The review page in English and French, is it live?", "Both locales, yes.", "Perfecto. One less thing!"],
    ["Every time I open Asana there's a new sell sheet lol", "And every time I add it lol", "Teamwork!"]
  ] : [
    ["Thanks for the Element sell sheets, they look great on the site.", "Anytime! Check the French one too.", "Already did. Perfect."],
    ["The Allegro 14 updates are live?", "Yes, all done.", "Amazing, thank you!"],
    ["How is the Cadet F-Series going?", "Almost there, the images are loading now.", "So close! Can't wait to see them."],
    ["Did you see my garage heater questions?", "Yes, I'll answer them in Asana today.", "Thank you!"],
    ["The Com-Pak pages look so much better now.", "The new images helped a lot.", "Customers are going to love it."],
    ["Did you find what was wrong with the LCM info?", "Still checking, it comes from the product data.", "Okay, let me know if you need anything from me."],
    ["The thermostat compatibility page saved me so many emails.", "That's the goal!", "Seriously, thank you."],
    ["I keep a list of things for you lol", "I know, I see Asana lol", "At least they're small ones!"]
  ]);
  /* now and then someone feels watched, the way a person would (they are: by whoever has the office open). Never
     anything that sounds like they know it is a screen (clicks, zoom, the camera turning). Only twice a day, once in the
     morning and once after 1 pm, and never the same one twice in a day, so they stay a surprise */
  if (!a.guest && !b.guest && !a.remote && !b.remote && (DAY.h < 13 ? (WATCHN.am || 0) < 2 : (WATCHN.pm || 0) < 2)) (function(sets){
    var k = Math.floor(R() * sets.length); if (!WATCHN.used[k]) add(1.6, "watch" + k, sets[k]);
  })([
    ["Sometimes I feel like somebody is watching us.", "Like, from above?", "Exactly. Wave, just in case."],
    ["Don't you feel like someone is watching us?", "You mean the security cameras?", "No, no... I don't know. It's like I can feel them looking at me."],
    ["Do you ever feel like we're in a video game?", "Every Monday.", "If we are, I want a better outfit lol"],
    ["Hi to whoever is watching!", "Who are you talking to?", "No idea. It felt right."],
    ["Do you think they can hear us?", "Who?", "Never mind. Smile, just in case."],
    ["Don't you ever feel like we live in a simulation? Like somebody is controlling us?", "Hmm. Now that you say it...", "Anyway. Crazy thought of the day."],
    ["What if the cat knows something we don't?", "Pixel definitely knows something.", "I knew it."],
    ["Sometimes I get dizzy in here, like the whole office is slowly spinning. Doesn't that happen to you?", "Maybe you need more water.", "Or less coffee lol"],
    ["Do you ever get deja vu here? Like this exact moment already happened.", "All the time, honestly.", "Okay, so it's not just me."],
    ["Have you ever felt like every day is the same day? Same coffee, same chair...", "That's called a job lol", "Fair. Very fair."],
    ["I had the weirdest dream. We were all tiny, inside a little box, working.", "That's oddly specific.", "Right? I can't stop thinking about it."]
  ]);
  /* opinions: a small disagreement, then they make peace */
  if (!a.remote && !b.remote && !a.guest && !b.guest) {
    var OA = OPINIONS;
    if (OA.fireplace[a.id] && OA.fireplace[b.id]) {
      if (OA.fireplace[a.id] !== OA.fireplace[b.id]) add(1.1, "opf" + bondKey(a, b), ["Best fireplace we make? The " + OA.fireplace[a.id] + ", easy.", "No way. The " + OA.fireplace[b.id] + " wins.", choose(["Agree to disagree lol", "Okay, they're both great.", "We'll settle this at the next show."])]);
      else add(0.5, "opf" + bondKey(a, b), ["The " + OA.fireplace[a.id] + " is still the best one we make.", "Finally, someone with taste.", "Ha!"]);
    }
    if (OA.pineapple[a.id] !== undefined && OA.pineapple[b.id] !== undefined && OA.pineapple[a.id] !== OA.pineapple[b.id])
      add(1.2, "opp" + bondKey(a, b), OA.pineapple[a.id] ? ["Pineapple on the pizza on the 24th. Just saying.", "Absolutely not.", "One day you'll see lol"] : ["Please tell me nobody orders pineapple on the 24th.", "I'm ordering pineapple.", "Of course you are lol"]);
    if (OA.season[a.id] && OA.season[b.id] && OA.season[a.id] !== OA.season[b.id])
      add(0.9, "ops" + bondKey(a, b), OA.season[a.id] === "winter" ? ["Honestly I love this time of year. Snow, cozy, all of it.", "Summer forever. I'm already counting the days.", "We'll never agree on this lol"] : ["I miss summer so much.", "Not me. Winter is the best season.", "You work at a heating company, of course you'd say that lol"]);
    if (OA.cameras[a.id] !== undefined && OA.cameras[b.id] !== undefined && OA.cameras[a.id] !== OA.cameras[b.id])
      add(0.8, "opc" + bondKey(a, b), OA.cameras[a.id] ? ["Cameras on for Friday's call, right?", "Do we have to? lol", "Yes! It's nicer to see everyone."] : ["Can we keep cameras off on Friday?", "No! I like seeing everyone.", "Fine. Hair day it is lol"]);
  }
  /* frustrated: it comes up */
  if (a.frus > 0.5 && a.frusWhy) add(3, "fr" + a.id + (a.frusAt || 0).toFixed(0), ["Sorry if I'm grumpy. " + a.frusWhy.charAt(0).toUpperCase() + a.frusWhy.slice(1) + ".",
    choose(["Oh no. Want me to take a look?", "Ugh, been there. Take a break?", "That's the worst. You've got this."]), choose(["Thanks. I needed that.", "Maybe after lunch lol", "Okay, deep breath."])]);
  /* what they were on yesterday */
  if (b.yday && !b.remote) add(1.2, "yd" + b.id + dayKey(), ["Did you finish " + lc(b.yday) + " yesterday?", choose(["Yes! Finally.", "Almost lol. Today for sure.", "Don't ask.", "Mostly. Small fixes left."])]);
  if (DAY.eom) add(1.4, "eom" + a.id, choose([["Month end. Send help.", "Reports due again?", "Every. Single. Month."], ["How's month end treating you?", "Ask me on Monday lol", "That bad, huh."]]));
  if (PLYTIX.lastAt && WT() - PLYTIX.lastAt < 1800 && PLYTIX_TEAM[a.id] && PLYTIX_TEAM[b.id]) add(2, "pd" + a.id, ["That Plytix outage though.", "I lost twenty minutes lol", "At least it came back."]);
  if (TREATS.on && b.hadTreat) add(1.6, "tr" + a.id + b.id, ["Did you try the cookies?", "Two of them. Don't judge.", "No judgement here lol"]);
  var SWX = simWx(WT()), wk = SWX.kind, tc = SWX.temp;
  /* small talk about what is really going on outside (Open-Meteo, Cambridge ON) */
  if (wk === "snow") add(2.4, "wr1", [["Look at it come down out there.", "It's really snowing now.", "So much snow!"], ["The drive home will be slow lol", "So pretty though.", "Snow tires, finally lol"], ["Leave early lol", "Very festive.", "Smart move."]]);
  if (wk === "rain") add(2.2, "wr2", [["It's pouring out there.", "Rain again?", "This rain won't stop."], ["And I left my umbrella in the car lol", "Better than snow, I guess.", "December rain, weird."], ["Classic lol", "For now lol", "So weird."]]);
  if (wk === "cloud") add(1.2, "wr6", [["So grey out today.", "Not much sun today.", "Very grey morning."], ["Typical December.", "Lights on all day lol", "Feels like snow."], ["True.", "Cozy though.", "We'll see."]]);
  if (tc !== null && tc > -5 && tc <= 2) add(1.6, "wr7", [["It's " + tc + " out there. Not that bad.", "Only " + tc + " degrees today.", "It's " + tc + " outside."], ["Still needed my big coat.", "My car disagrees lol", "Warm for December."], ["Same lol", "Fair lol", "I'll take it."]]);
  if (tc !== null && tc <= -5) add(2.2, "wr3", [["It's " + tc + " out there!", "Did you see it's " + tc + "?", "Seriously cold today, " + tc + "."], ["My car barely started.", "My fingers froze on the steering wheel.", "Fireplace weather."], ["Stay warm.", "Gloves tomorrow lol", "For sure."]]);
  if (tc !== null && tc >= 27) add(2.0, "wr4", [["It's " + tc + " degrees outside.", "So hot today."], ["Too hot to think.", "AC please."], ["Agreed.", "Ice cream later?"]]);
  if (wk === "clear" && SWX.isDay) add(1.2, "wr5", [["Look at that sun.", "Beautiful day out.", "Blue sky today!"], ["Finally.", "Lunch walk later?", "I'll take it."], ["Let's go.", "Deal.", "Same."]]);
  var mo = DAY.d.getMonth();
  if (tc !== null ? tc <= 0 : (mo >= 10 || mo <= 2)) add(1.5, "w1", [["Freezing out there today.", "My nose is still frozen lol", "It's so cold outside."], ["Good thing it's warm in here.", "Hot " + bd + " time.", "Winter is here lol"], ["The best perk lol", "Exactly.", "For real."]]);
  else if (tc !== null ? tc >= 18 && wk === "clear" : (mo >= 5 && mo <= 7)) add(1.5, "w2", [["It's so nice out.", "Beautiful day."], ["And we're inside lol", "Patio lunch?"], ["Lunch outside then.", "Deal."]]);
  /* 5. how the other one looks */
  var bm = b.mood.kind, am = a.mood.kind;
  if (bm === "tired") add(2.4, "mt" + b.id, [["You look tired. Long day?", "Rough night?", "Need a break?"], ["Long week, more like.", "Didn't sleep much lol", "Maybe a short one lol"], ["Want me to grab you a " + bd + "?", "Take it easy today.", "Go for it."]]);
  if (bm === "stressed") add(2.4, "ms" + b.id, [["You okay? You look busy.", "Lots going on today?", "Can I help with anything?"], ["Just a lot at once.", "Three deadlines lol", "I'll be okay, thanks."], ["Shout if you need a hand.", "One at a time.", "Anytime."]]);
  if (am === "excited" || am === "great") add(1.8, "mg" + a.id, [["Guess who just finished a big task?", "I just crossed off the biggest thing on my list.", "Big win this morning!"], ["No way! Nice one.", "Look at you!", "What was it?"], ["Celebrating with a " + ad + ".", "Feels so good.", "Tell you at lunch lol"]]);
  if (bm === "excited" && !DAY.homeSoon) add(1.6, "me" + b.id, [["You're in a good mood today!", "Someone's happy today.", "Big smile today!"], ["Good things happening.", "Good news this morning!", "Just a good day lol"], ["Love that.", "Tell me later!", "Love it."]]);

  /* 6. they know each other */
  var met = (a.met && a.met[b.id]) || 0;
  if (met >= 2) add(1.6, "again" + a.id + b.id, [["Back again?", "Me again lol", "Hi again!"], ["Always welcome.", "Twice in one day lol", "What's up?"], ["Thanks lol", "Can't stay away lol", "Just saying hi."]]);
  /* 6b. pets: Carla and Erica have two dogs each, Stephanie and Debbie have a cat */
  var PETS = { carla:"dogs", erica:"dogs", stephanie:"cat", debbie:"cat" }, pa = PETS[a.id], pb = PETS[b.id];
  if (pb === "dogs") { add(2.0, "pd1" + b.id, [["How are the dogs?", "How are your pups doing?", "Any news from the dogs?"], ["Full of energy, as always.", "They found the snow and lost their minds lol", "Asleep on the couch, probably."], ["Love that.", "Best thing ever lol", "Living the life."]]); add(1.6, "pd2" + b.id, [["Did the dogs let you sleep?", "Who walks the dogs in this cold?", "Do the dogs like the snow?"], ["Both on the bed again lol", "Me, at six am lol", "They love it more than me."], ["So no lol", "Dedication.", "Of course lol"]]); }
  /* Debbie's cat has a name: Pixel */
  var bCat = b.id === "debbie" ? "Pixel" : "your cat", aCat = a.id === "debbie" ? "Pixel" : "My cat";
  if (pb === "cat") { add(2.0, "pc1" + b.id, [["How's " + bCat + " doing?", "Any news from " + bCat + "?", "Is " + bCat + " ready for Christmas?"], ["Sleeping in the sun all day.", "Found a box and won't leave it.", "Already attacked the tree lol"], ["The dream.", "Classic cat.", "Of course lol"]]); add(1.6, "pc2" + b.id, [["Does " + bCat + " miss you during the day?", "What does " + bCat + " do all day?"], ["Not at all lol", "Sleeps. Then sleeps more."], ["Cats lol", "Goals lol"]]); }
  if (pa === "cat" && pb === "cat") add(2.6, "pcc", [aCat + " sat on my laptop all weekend.", b.id === "debbie" ? "Pixel does the same with my keyboard." : "Mine does the same with my keyboard.", "They just want attention lol"]);
  if (pa === "dogs" && pb === "dogs") add(2.6, "pdd", [["We should do a dog playdate.", "Our dogs would be best friends."], ["Four dogs in one park? Brave lol", "Saturday morning?"], ["Saturday it is.", "Let's do it."]]);
  if (pa === "dogs" && pb === "cat") add(1.8, "pdc" + a.id, ["My dogs would love " + bCat + ".", (b.id === "debbie" ? "Pixel" : "My cat") + " would not agree lol", "Fair lol"]);
  if (pa === "cat" && pb === "dogs") add(1.8, "pcd" + a.id, ["Two dogs? How do you do it?", "Long walks and lots of coffee.", "Respect."]);
  /* 6c. office lore: we won the company Pumpkin Harvest event, and Stephanie came as Bad Bunny for Halloween (rare) */
  add(0.45, "ph1", ["Still can't believe we won the Pumpkin Harvest.", "Best team, obviously.", "The trophy stays on our floor."]);
  add(0.35, "ph2", ["Same pumpkin strategy next year?", "Never change a winning recipe.", "Two years in a row, let's go."]);
  if (b.id === "stephanie") { add(0.6, "bb1", ["Benito! I mean, Stephanie.", "Ha ha. Very funny.", "That costume will live forever."]); add(0.5, "bb2", ["Any concerts this weekend, Bad Bunny?", "Only in the car, with the windows up.", "Fair."]); }
  if (a.id === "stephanie") add(0.4, "bb3", ["I'm retiring the Bad Bunny costume.", "Nooo, it was iconic!", "Fine. Maybe one more time."]);

  /* 7. everyday life */
  if (aff(a, b) >= 2) {
    add(1.6, "f1", [["Coffee later?", "Walk to the kitchen with me?", "Lunch together tomorrow?"], ["Always.", "Sure, let's go.", "Deal."], ["Three o'clock?", "Perfect.", "It's a date lol"]]);
    add(1.5, "f2", [["I saved you a chocolate.", "I brought you a little something.", "Look what I found for you."], ["You're the best!", "Aw, thank you!", "No way! Thanks!"], ["Anytime.", "Of course.", "You deserve it."]]);
    add(1.4, "f3", [["How's your family doing?", "How are your parents?", "Everyone good at home?"], ["All good, thanks for asking.", "Busy, but good.", "Getting ready for the holidays."], ["Glad to hear it.", "Love that.", "Fun!"]]);
    add(1.3, "f4", [["I have to tell you something funny later.", "You won't believe what happened yesterday.", "Remind me to tell you a story at lunch."], ["Tell me now!", "Ooh, okay.", "Can't wait."], ["Later lol", "It's a good one.", "Deal."]]);
    add(1.2, "f5", [["Thanks for your help yesterday.", "You saved me this morning, thanks.", "Thanks for covering for me."], ["Anytime!", "Of course.", "That's what we're here for."], ["You're the best.", "Owe you one.", "Thanks!"]]);
  }

  /* 8. what the team is busy with this month */
  TEAM_TOPICS.forEach(function(tp, i){ if (topicFits(tp, a, b)) add(tp.who ? 1.3 : 2.2, "tm" + i, tp.L); });

  /* 9. a bit of work, now as a real back and forth */
  var wk = LINES[a.id];
  if (wk) add(0.9, "wk" + a.id + Math.floor(R() * 4), [choose(wk), choose(["Nice. Need a hand?", "Busy day, huh?", "Tell me how it goes.", "You're on fire today lol", "Want me to take a look?"]), choose(["I'll shout if I do.", "Very busy lol", "Will do.", "Thanks!", "Maybe later, thanks."])]);

  if (!C.length && CHAT_RECENT.length && !chatter.retry) {
    /* used them all: forget the oldest half and pick again */
    CHAT_RECENT.splice(0, Math.ceil(CHAT_RECENT.length / 2)); chatter.retry = true;
    var again = chatter(a, b, t, casualOnly); chatter.retry = false; return again;
  }
  if (!C.length) return [choose(LINES[a.id] || ["Hey!"]), "Hey!"];
  if (casualOnly) { var cc = C.filter(function(c){ return !/^(tm|wk)/.test(c.key); }); if (cc.length) C = cc; }
  var tot = 0; C.forEach(function(c){ tot += c.w; });
  var r = R() * tot, pick = C[0];
  for (var i = 0; i < C.length; i++) { r -= C[i].w; if (r <= 0) { pick = C[i]; break; } }
  if (pick.ev) pick.ev.used++;
  saidKey(pick.key);
  if (pick.learn) { learnNews(pick.learn[0], pick.learn[1]); if (pick.learn[2]) { (KNOWFROM[pick.learn[1]] = KNOWFROM[pick.learn[1]] || {})[pick.learn[0].id] = pick.learn[2].id; } }
  if (pick.vq) pick.vq.told = true;
  if (pick.wn !== undefined) WNEWS_USED[pick.wn] = 1;
  /* talking it through takes the edge off */
  if (/^fr/.test(pick.key)) a.frus = (a.frus || 0) * 0.5;
  var out = pick.lines.slice();
  if (out.length > 2 && pick.wn === undefined && R() < 0.3) out.pop();
  out.casual = !/^(tm|wk)/.test(pick.key);
  if (pick.wn !== undefined) out.news = true;
  return out;
}

/* ---------- chats with a rare small bubble ---------- */
var chats = [];
/* 10 Dec (Luis): the office has to feel alive. When no chat has shown bubbles for a few seconds, the next person who
   decides something prefers to talk to a neighbour, so a visible conversation starts about every 20 seconds */
var CHATQ = { end:0, gap:6 };
window.__chatq = CHATQ;
/* what someone says out loud is world state: it comes from the director's chats and SAYS, so sayAt(p, t) is the
   same on every screen (season small talk and Pixel included). A line that is only a look on one screen would go
   to p.fxSay / FXSAYS, which never feed back into the world. */
var FXSAYS = [];
function showBubble(p, text){ if (p && !p.guest) p.fxSay = text || null; }
function fxSayLater(p, text, t0, dur){ if (p && !p.guest) FXSAYS.push({ p:p, text:text, t0:t0, t1:t0 + dur + 1.2 }); }
function chatLine(c, p, t){
  var u = t - c.t0;
  if (u > c.dur || u <= 0.6) return null;
  var i = Math.floor((u - 0.6) / LINE_GAP), inLine = u - 0.6 - i * LINE_GAP < LINE_GAP - 0.25;
  if (!inLine || i >= c.lines.length) return null;
  return (i % 2 === 0 ? c.a : c.b) === p ? c.lines[i] : null;
}
/* the world's bubble for p at world time t (null = nothing) */
function sayAt(p, t){
  if (!p || p.guest) return null;
  var i, c, s, best = null;
  for (i = 0; i < chats.length; i++) { c = chats[i]; if ((c.a === p || c.b === p) && t - c.t0 <= c.dur) { if (!c.bubbles) return null; return visAt(p, t) ? chatLine(c, p, t) : null; } }
  if (p.chatWith) return null;
  for (i = 0; i < SAYS.length; i++) { s = SAYS[i]; if (s.p === p && t >= s.t0 && t <= s.t1 && (!best || s.t0 >= best.t0)) best = s; }
  return best ? best.text : null;
}
/* what the screen shows: the world's bubble first, then the look-only ones */
function bubbleAt(p, t){
  var w = sayAt(p, t); if (w) return w;
  for (var i = FXSAYS.length - 1; i >= 0; i--) { var s = FXSAYS[i]; if (t > s.t1) { FXSAYS.splice(i, 1); continue; } if (s.p === p && t >= s.t0) return s.text; }
  return p.fxSay || null;
}
function drawBubble(p, text){
  if (!p.bubble) return;
  if (text) {
    if (p.bubble.textContent !== text) p.bubble.textContent = text;
    if (!p.bubbleOn) { p.bubbleOn = true; p.bubble.classList.add("show"); }
  } else if (p.bubbleOn) { p.bubbleOn = false; p.bubble.classList.remove("show"); }
}
function startChat(a, b, t, dur, lines){
  var talky = !a.guest && !b.guest && !chats.some(function(c){ return c.bubbles; }) && (lines ? true : R() < 0.8);
  if (!lines) {
    var fit = Math.max(2, Math.floor((dur - 0.6) / LINE_GAP));
    /* news of the day only goes in a chat that shows its bubbles and has room for all of its lines */
    chatter.room = talky ? fit : 0;
    lines = chatter(a, b, t); chatter.room = 0;
    if (lines.length > fit) lines = lines.slice(0, fit);
  }
  a.met = a.met || {}; b.met = b.met || {};
  bond(a, b, 0.02);
  if (!b.remote && b.typeOn && b.needs.focus > 0.7) {
    b.interrupts = (b.interrupts || []).filter(function(x){ return t - x < 900; }); b.interrupts.push(t);
    bond(a, b, -0.06);
    if (b.interrupts.length >= 3) {
      b.interrupts = []; b.dnd = t + dur + 360;
      sayLater(b, choose(["Okay, headphones on. I need to focus for a bit.", "Headphones on, back in a few minutes.", "I really need to finish this. Headphones on."]), t + dur + 0.4, 3.2);
      startAct(b, "headphones", t + dur + 0.6, 1.8);
      moodShift(b, -0.1, "I kept getting interrupted");
      (b.memo = b.memo || []).push({ t:t, text:"I kept getting interrupted this morning, so I put my headphones on for a while." });
    }
  }
  a.met[b.id] = (a.met[b.id] || 0) + 1; b.met[a.id] = (b.met[a.id] || 0) + 1;
  chats.push({ a:a, b:b, t0:t, dur:dur, bubbles:talky, lines:lines });
  if (talky) { CHATQ.end = Math.max(CHATQ.end, t + dur); CHATQ.log = (CHATQ.log || []).concat([[Math.round(t), a.id, b.id, lines[0]]]).slice(-40); }
  if (b.id === "luis" && luisDeepWork(b)) moodShift(b, -0.2, "I got pulled out of the zone");
  else moodShift(b, 0.08, "I just had a good chat with " + a.name);
  moodShift(a, 0.08, "I just had a good chat with " + b.name);
  a.lastEvent = { kind:"chat", with:b.name, t:t }; b.lastEvent = { kind:"chat", with:a.name, t:t };
  a.chatWith = b; b.chatWith = a; NAPS[a.idx] = 0; NAPS[b.idx] = 0;
  a.needs.social = Math.max(0, a.needs.social - 0.7); b.needs.social = Math.max(0, b.needs.social - 0.6);
  b.needs.focus *= 0.6;
}
/* director: laughs, chime-ins and the end of each chat */
function simChats(t){
  chats = chats.filter(function(c){
    var u = t - c.t0;
    if (c.bubbles) {
      var i = Math.floor((u - 0.6) / LINE_GAP);
      /* the one listening laughs now and then at a casual line, and a laugh is catching */
      if (i !== c.li && i >= 0 && i < c.lines.length && u > 0.6) {
        c.li = i;
        if (c.lines.casual && i > 0 && R() < 0.3) { var lq = i % 2 === 0 ? c.b : c.a; lq.laughUntil = t + 1.8; lq.smileUntil = t + 3; catchLaugh(lq, t); }
      }
    }
    if (u > c.dur && c.bubbles && !c.chimed && !c.a.remote && !c.b.remote && c.a.state === "sit" && c.b.state === "sit" && R() < 0.3) {
      c.chimed = true;
      var mx = (c.a.seat.x + c.b.seat.x) / 2, mz = (c.a.seat.z + c.b.seat.z) / 2;
      var ear = PEOPLE.filter(function(q){ return q !== c.a && q !== c.b && !q.guest && !q.remote && available(q) && !q.act && Math.hypot(q.seat.x - mx, q.seat.z - mz) < 2.4 && !luisDeepWork(q) && !tooBusy(q) && q.needs.social > 0.3; });
      if (ear.length) {
        var eq = ear.sort(function(x, y){ return x.idx - y.idx; })[Math.floor(R() * ear.length)], who = R() < 0.5 ? c.a : c.b;
        startAct(eq, "turn", t + 0.6, 6, who); startAct(who, "turn", t + 0.4, 6, eq);
        var line = choose(c.lines.casual ? ["Wait, what did I miss?", "Ha, same here.", "Okay now I'm listening.", "Count me in on that.", "I heard that!", "Oh I have opinions on this."]
          : ["Sorry, couldn't help overhearing. I can help with that.", "I ran into the same thing yesterday.", "Loop me in on that one?", "I've got notes on that if you need them."]);
        sayLater(eq, line, t + 0.9, 2.8);
        sayLater(who, choose(c.lines.casual ? ["Ha, of course you heard.", "Join the club!", "You're always listening lol"] : ["Oh perfect, thanks!", "Yes please, I'll send it over.", "Great, let's sync after."]), t + 4.2, 2.6);
        eq.needs.social = Math.max(0, eq.needs.social - 0.3);
        eq.decideAt = Math.max(eq.decideAt, t + 8); who.decideAt = Math.max(who.decideAt, t + 8);
      }
    }
    if (u > c.dur) {
      if (!c.a.remote) c.a.restSwivel = R() * 0.36 - 0.18;
      if (!c.b.remote) c.b.restSwivel = R() * 0.36 - 0.18;
      NAPS[c.a.idx] = 0; NAPS[c.b.idx] = 0;
      if (c.a.chatWith === c.b) c.a.chatWith = null;
      if (c.b.chatWith === c.a) c.b.chatWith = null;
      return false;
    }
    return true;
  });
}
/* ---------- who chats with whom ----------
   Everyone gets along with everyone the same: no favourites and nobody is closer or further from anyone,
   so the office never suggests anything about real relationships. Luis keeps to himself. */
function bondKey(a, b){ return a.id < b.id ? a.id + "|" + b.id : b.id + "|" + a.id; }
/* remember something nice that happened: each side keeps a line they can bring up in a chat */
function bond(a, b, dv, memA, memB){
  if (!a || !b || a.guest || b.guest || a === b) return;
  var t = WT();
  if (memA) (a.memo = a.memo || []).push({ t:t, text:memA });
  if (memB) (b.memo = b.memo || []).push({ t:t, text:memB });
}
function recentMemo(p){ var m = p.memo && p.memo[p.memo.length - 1]; return m && WT() - m.t < 1800 ? m.text : ""; }
function aff(a, b){ return a.id === "luis" || b.id === "luis" ? 0.25 : 1; }
function pickByAff(p, list){ var tot = 0; list.forEach(function(q){ tot += aff(p, q); }); var r = R() * tot; for (var i = 0; i < list.length; i++) { r -= aff(p, list[i]); if (r <= 0) return list[i]; } return list[0]; }

/* ---------- decisions ---------- */
function available(q){ return q.state === "sit" && visAt(q, WT()) && !q.chatWith && !q.visitor && !q.answering && !(q.dnd > WT()) && !(q.act && q.act.plan); }
function neighbours(p){ return PEOPLE.filter(function(q){ return q !== p && Math.abs(q.z - p.z) < 2.0 && available(q); }); }
function bossAway(p){ return PEOPLE.some(function(q){ return q !== p && q.trip && q.trip.kind === "meeting"; }); }
function luisDeepWork(q){ return q.id === "luis" && q.typeOn && q.needs.focus > 0.5; }
/* ---------- smarter people ----------
   who knows what, frustration with a cause, reading the room, plans made together,
   opinions, delegation from the managers, what the viewer asked, rumours that grow */
var EXPERTS = [
  { re:/fireplace|flame|Optimyst|Revillusion|Ignite|electric fire/i, id:"stephanie", topic:"fireplace" },
  { re:/heat|baseboard|heater|wattage|convector|thermostat/i, id:"debbie", topic:"heater" },
  { re:/page|site|web|menu|link|Convectair|Cadet|SEO|QR|download/i, id:"luis", topic:"website" },
  { re:/image|photo|banner|design|picture|retouch/i, id:"olivia", topic:"image" },
  { re:/booth|event|show|tradeshow|dealer visit/i, id:"carla", topic:"events" },
  { re:/budget|report|plan|forecast|numbers|quarter/i, id:"erica", topic:"numbers" }
];
function expertFor(text, p){
  for (var i = 0; i < EXPERTS.length; i++) { var e = EXPERTS[i]; if (e.re.test(text || "") && e.id !== p.id && BY[e.id]) return { q:BY[e.id], topic:e.topic }; }
  return null;
}
/* frustration: something went wrong, it shows, and it fades or gets fixed */
function frustrate(p, t, why, amt){
  if (!p || p.remote || p.guest) return;
  p.frus = Math.max(p.frus || 0, amt || 0.85); p.frusWhy = why; p.frusAt = t;
  moodShift(p, -0.15, why);
}
/* reading the room: don't walk up to someone mid frustration or mid celebration */
var MOODY_ACTS = { facepalm:1, fist:1, rubeyes:1 };
function moodyNow(q){ return (q.frus || 0) > 0.6 || !!(q.act && MOODY_ACTS[q.act.n]); }
/* opinions they hold, and argue about a little */
var OPINIONS = {
  fireplace:{ stephanie:"Revillusion", olivia:"Revillusion", allyson:"Revillusion", carla:"Optimyst", debbie:"Optimyst", luis:"Ignite XL", erica:"Ignite XL", stephanieb:"Optimyst", marissa:"Revillusion" },
  pineapple:{ carla:1, luis:1, debbie:1, stephanie:0, olivia:0, erica:0, allyson:0, stephanieb:1, marissa:0 },
  season:{ stephanie:"winter", debbie:"winter", olivia:"winter", carla:"summer", luis:"summer", erica:"summer", allyson:"summer", stephanieb:"winter", marissa:"summer" },
  cameras:{ erica:1, allyson:1, carla:1, stephanie:0, debbie:0, olivia:0, luis:0, stephanieb:1, marissa:1 }
};
/* the managers hand out work that fits each person */
var DELEGATE = {
  stephanie:["Update the flame specs sheet", "Check the Revillusion dealer questions", "Review the new fireplace photos"],
  debbie:["Check the heater wattages", "Answer the baseboard dealer email", "Update the heater price list"],
  olivia:["Resize the banner for the dealers", "Pick photos for the newsletter", "Retouch the new product shots"],
  carla:["Send the booth list to the dealers", "Book the trailer for the next show", "Confirm the event dates"],
  luis:["Fix a link on the Cadet page", "Add the new manual to the downloads page", "Update the homepage banner"],
  marissa:["Clean up the shared design folder", "Send the team update", "Resize the images for the newsletter"]
};
function lc(s){ return s ? s.charAt(0).toLowerCase() + s.slice(1) : ""; }
/* too busy to talk right now: a deadline close, or deep in it */
function tooBusy(q){ if (q.remote || q.guest) return false; var g = goalNow(q); return !!g && (g.urg > 0.55 || (q.typeOn && q.needs.focus > 0.85 && g.urg > 0.3)); }
function invite(p, q, t, lines, dur){ var d = dur || Math.max(5, 0.9 + lines.length * LINE_GAP); startAct(p, "turn", t, d, q); startAct(q, "turn", t, d, p); startChat(p, q, t, d + 0.4, lines); return d; }

function decide(p, t){
  var n = p.needs, w = p.w, opts = [];
  var gl = goalNow(p), urg = gl ? gl.urg : 0;
  opts.push({ k:"work", s:0.85 * w.focus * (0.6 + n.energy * 0.6) + n.focus * 0.3 + urg * 0.6 + (DAY.eom ? 0.25 : 0) + (p.lateToday && DAY.h > 16.3 ? 0.5 : 0) + rand(0, 0.3) });
  var mv = p.mood.v, prof = PROFILE[p.id];
  /* quieter on Monday, chattier on Friday, heads down at month end */
  var sociable = (1 - 0.6 * (p.frus || 0)) * (1 + 0.5 * mv) * (1 - 0.55 * urg) * (DAY.fri && DAY.h > 14 ? 1.25 : 1) * (DAY.wd === 1 ? 0.75 : DAY.fri ? 1.12 : 1) * (DAY.eom ? 0.8 : 1);
  var withdrawn = p.mood.kind === "stressed" && prof.traits.stressTol < 0.6;
  opts.push({ k:"micro", s:(1 - n.energy) * 0.9 * w.breaky + (mv < 0 ? 0.25 : 0) + (DAY.h > 14.4 && DAY.h < 15.6 ? 0.25 : 0) + rand(0, 0.6) });
  var coffeeN = 0, qi, q;
  for (qi = 0; qi < PEOPLE.length; qi++) if (PEOPLE[qi].trip && PEOPLE[qi].trip.kind === "coffee") coffeeN++;
  if (coffeeN < (DAY.coffee > 1.8 ? 2 : 1)) opts.push({ k:"coffee", s:n.coffee * 1.3 * w.coffee * (DAY.coffee > 1.8 ? 1.25 : 1) + rand(0, 0.25) });
  /* one pass over everyone: who to walk over to, and who is near enough to talk to from the desk */
  var best = null, bs = -1, nbs = [];
  for (qi = 0; qi < PEOPLE.length; qi++) {
    q = PEOPLE[qi];
    if (q === p || !available(q)) continue;
    var moody = moodyNow(q);
    if (Math.abs(q.z - p.z) < 2.0 && !moody && !luisDeepWork(q)) nbs.push(q);
    if (moody && !q.remote) { if (!p.waitFor && aff(p, q) >= 1.2 && R() < 0.3) p.waitFor = { q:q, at:t + rand(150, 360) }; continue; }
    var sc = n.social * w.social * 1.35 * sociable + rand(0, 0.3);
    if (luisDeepWork(q)) sc *= 0.2;
    if (Math.abs(q.z - p.z) < 2.2) sc *= 1.1;
    if (q.walker && p.walker) sc *= 0.6;
    sc *= 0.6 + 0.4 * aff(p, q);
    if (q.id === "luis" && p.walker) sc *= 0.12; /* the managers talk to Luis on Teams, they almost never walk over */
    if (sc > bs) { bs = sc; best = q; }
  }
  var newsy = !withdrawn && wnewsMine(p, t) ? 3 : 0;
  var quiet = t > CHATQ.end + CHATQ.gap && !chats.some(function(c){ return c.bubbles; }) && !p.guest && DAY.h > 8.3 && DAY.h < 17.2 && !lunchNow(p) ? 4 : 0;
  if (best && !withdrawn) opts.push({ k:"visit", s:bs * 0.45 + newsy * 0.5, q:best });
  if (nbs.length && !withdrawn) { var tq = pickByAff(p, nbs); opts.push({ k:"talk", s:n.social * w.shop * 1.1 * sociable * (0.7 + 0.3 * aff(p, tq)) + rand(0, 0.3) + newsy + quiet, q:tq }); }
  /* Carla checks on anyone who seems down */
  /* Carla checks on someone who seems down, but rarely and never the same person twice within the hour */
  if (p.id === "carla" && R() < 0.25) PEOPLE.forEach(function(q){
    if (q !== p && !q.guest && available(q) && q.mood.v < -0.3 && !luisDeepWork(q) && !(q.caredAt && t - q.caredAt < 3600)) opts.push({ k:"visit", s:0.9 + rand(0, 0.4), q:q, care:true });
  });
  /* walk up to a wall screen and talk to a remote colleague */
  REMOTE.forEach(function(rq){
    if (rq.visitor || rq.chatWith || rq.answering || withdrawn || remoteOffNow(rq)) return;
    opts.push({ k:"visit", s:(n.social * w.social * 0.95 * sociable + rand(0, 0.3)) * 0.4, q:rq });
  });
  /* stuck on something with a deadline: ask the person they trust most */
  if (gl && gl.urg > 0.45 && !(p.askedAt && t - p.askedAt < 1500) && !p.walker) {
    var helpers = PEOPLE.filter(function(q){ return q !== p && !q.guest && !q.remote && available(q) && !luisDeepWork(q) && !lunchNow(q) && !moodyNow(q); });
    if (helpers.length) {
      /* whoever knows the subject best; if they are not around, the colleague they trust most */
      var ex = expertFor(gl.g.label, p), hq = ex && helpers.indexOf(ex.q) >= 0 ? ex.q : pickByAff(p, helpers);
      opts.push({ k:"askhelp", s:(gl.urg - 0.35) * 1.6 * (p.mood.kind === "stressed" ? 1.4 : 1) + (p.frus || 0) * 0.8 + rand(0, 0.3), q:hq, g:gl.g, topic:ex && ex.q === hq ? ex.topic : null });
    }
  }
  /* a promise from earlier: "I'll come find you". Kept once the deadline is off their back */
  if (p.owe && t > p.owe.at && !tooBusy(p)) {
    var oq = p.owe.to;
    if (homeNow(oq) || oq.state === "away" || t - p.owe.at > 2400) p.owe = null;
    else if (available(oq)) opts.push({ k:"visit", s:2.5, q:oq, owe:true });
  }
  /* waited for someone to calm down: now go over */
  if (p.waitFor && t > p.waitFor.at) {
    var wq = p.waitFor.q;
    if (homeNow(wq) || t - p.waitFor.at > 1800) p.waitFor = null;
    else if (available(wq) && !moodyNow(wq)) opts.push({ k:"visit", s:1.6 + rand(0, 0.3), q:wq, waited:true });
  }
  /* a break they agreed on earlier: time to go */
  if (p.appt && p.appt.lead && DAY.h >= p.appt.h) {
    var aq = p.appt.with;
    if (homeNow(aq) || aq.state === "away" || DAY.h > p.appt.h + 0.4) {
      sayLater(p, choose(["Guess our " + fmtH(p.appt.h) + " break isn't happening lol", "Missed our break. Tomorrow!"]), t, 2.6);
      aq.appt = null; p.appt = null;
    } else if (available(aq)) opts.push({ k:"visit", s:3, q:aq, appt:true });
  }
  /* a task done for a manager: report back */
  if (p.report && t > p.report.at) {
    var mq = p.report.to;
    if (available(mq) && !moodyNow(mq)) opts.push({ k:"visit", s:2.2, q:mq, report:true });
    else if (homeNow(mq) || mq.state === "away" || t - p.report.at > 900) {
      sayLater(p, "Sent " + lc(p.report.label) + " to " + mq.name + " on Teams.", t, 3); p.report = null;
    }
  }
  /* the managers hand out a task or two a day, to whoever it fits and has room */
  if (p.walker && DAY.h > 9.3 && DAY.h < 15.5 && (p.delegated || 0) < 2 && !(p.delegatedAt && t - p.delegatedAt < 1500)) {
    var team = PEOPLE.filter(function(q){ return DELEGATE[q.id] && available(q) && !tooBusy(q) && !moodyNow(q) && !lunchNow(q) && !homeNow(q); });
    if (team.length) opts.push({ k:"visit", s:0.9 + rand(0, 0.5), q:choose(team), delegate:true });
  }
  /* printing something: a couple of times a day */
  p.printNeed = (p.printNeed === undefined ? rand(0, 0.5) : p.printNeed);
  if (!p.remote && LIFE.printers.length && !epPrinterDown()) opts.push({ k:"print", s:p.printNeed * 0.9 + rand(0, 0.2) });
  /* treats on the counter */
  if (TREATS.on && !p.hadTreat && !p.remote) opts.push({ k:"treat", s:0.75 + n.social * 0.3 + rand(0, 0.4) });
  /* friends look after whoever is having a rough day, not only Carla */
  if (p.id !== "carla" && R() < 0.15) PEOPLE.forEach(function(q){
    if (q !== p && !q.guest && available(q) && q.mood.v < -0.3 && aff(p, q) >= 2.2 && !luisDeepWork(q) && !(q.caredAt && t - q.caredAt < 3600)) opts.push({ k:"visit", s:0.8 + rand(0, 0.4), q:q, care:true });
  });
  /* requests for Luis: walk over or ask from the desk */
  if (REQUESTS[p.id] && available(BY.luis)) {
    if (p.lastReqAt === undefined) p.lastReqAt = -rand(40, 140);
    var since = t - p.lastReqAt;
    opts.push({ k:"request", s:(clamp(since / 110, 0, 1.4) + rand(0, 0.3)) * (p.walker ? 0.15 : 1) });
  }
  /* the best option (the first one on a tie) */
  var o = opts[0];
  for (qi = 1; qi < opts.length; qi++) if (opts[qi].s > o.s) o = opts[qi];
  /* less walking around: optional trips away from the desk are skipped about half the time
     (promises, agreed breaks, reports, delegated tasks and waited visits always happen) */
  var optionalWalk = (o.k === "visit" && !o.owe && !o.appt && !o.report && !o.delegate && !o.waited) || o.k === "coffee" || o.k === "print" || o.k === "treat" || o.k === "request";
  if (optionalWalk && R() < 0.45) o = opts.filter(function(x){ return x.k === "work"; })[0] || o;
  if (o.k === "work") {
    p.typeOn = true; p.typeNext = t + rand(3, 8); n.focus = Math.min(1, n.focus + 0.15);
    /* under pressure things break now and then: frustration, with a reason */
    if (gl && gl.urg > 0.45 && !(p.frus > 0.3) && R() < 0.06) {
      frustrate(p, t, lc(gl.g.label) + " keeps breaking");
      p.typeOn = false; startAct(p, "facepalm", t + 0.3, 2.6);
      sayLater(p, choose(["Ugh. Not again.", "Why won't this work??", "Seriously?!", "It was working five minutes ago..."]), t + 0.6, 2.6);
      return;
    }
    /* a typo, a glance at the keys */
    if (R() < 0.14) startAct(p, "lookdown", t + rand(1, 4), rand(1.2, 2.2));
  }
  else if (o.k === "micro") {
    var tired = (1 - n.energy) + (DAY.h > 15 ? 0.3 : 0) + (DAY.key === "slump" ? 0.2 : 0), cold = simWx(t).temp !== null && simWx(t).temp <= 1 && DAY.h < 11.5, rb = R();
    if (rb < 0.035 && !p.walker && !PEOPLE.some(function(q){ return q.trip && q.trip.label === WIN_LABEL; })) lifeWindow(p, t);
    else if (rb < 0.07) lifeStretch(p, t);
    else if (rb < 0.085 && !p.walker && !p.plan.call) lifePhoneWalk(p, t);
    else if (rb < 0.105 && !p.walker && lifeTv(p, t)) {}
    else if (cold && R() < 0.35) startAct(p, "warmhands", t, rand(3, 5));
    else if (R() < tired * 0.35) { var ty2 = R() < 0.6 ? "yawn" : "rubeyes"; startAct(p, ty2, t, ty2 === "yawn" ? 2.6 : 3.2); catchAct(p, ty2, t); }
    else if (DAY.key === "slump" && R() < 0.35) { p.typeOn = false; startAct(p, "phone", t, rand(18, 45)); }
    else {
      var mk = choose(POOLS[p.id]);
      if (mk === "write") { p.typeOn = false; p.mouseOn = false; startAct(p, "write", t, rand(25, 70)); }
      else { startAct(p, mk, t); if (mk === "stretch") catchAct(p, mk, t); }
    }
    n.energy = Math.min(1, n.energy + 0.12);
  }
  else if (o.k === "print") lifePrint(p, t);
  else if (o.k === "treat") lifeTreat(p, t);
  else if (o.k === "coffee") {
    /* ask a desk neighbour along; they say yes or no for their own reasons */
    var mates = neighbours(p).filter(function(q){ return !q.walker && !luisDeepWork(q) && !lunchNow(q) && aff(p, q) >= 1.2; });
    if (mates.length && R() < 0.55) {
      var cq = pickByAff(p, mates), cg = goalNow(cq), d1 = drinkOf(cq);
      var yes = !tooBusy(cq) && (cq.needs.coffee > 0.3 || cq.needs.energy < 0.5 || R() < 0.35);
      var ask = choose(["Coffee run, want to come?", "I'm getting a " + drinkOf(p) + ". Coming?", "Break time. Join me?", "Kitchen? I need to move a bit."]);
      var ans = yes ? choose(d1 === "water" ? ["Sure, I'll refill my water.", "Yes, my bottle is empty anyway."] : ["Yes please, I'm fading.", "Oh yes, perfect timing.", "Sure, let me grab my mug.", "Twist my arm. Let's go."])
        : cg && tooBusy(cq) ? "Can't, I need " + lc(cg.g.label) + " done by " + fmtH(cg.g.due) + "."
        : choose(["I'm good, thanks!", "Just had one, but thanks.", "Next time, I promise.", "I'll pass, I'm on a roll here."]);
      var dd = invite(p, cq, t, [ask, ans], 6);
      p.decideAt = t + dd + 1;
      p.pendingCoffee = t + dd + 0.6; p.coffeeWith = cq;
      if (yes) { cq.pendingCoffee = t + dd + 2.2; cq.coffeeWith = p; bond(p, cq, 0.05); }
    } else goTrip(p, t, "coffee", null, aislePath(p.seat, p.side, COFFEE_SPOT, 0));
  }
  else if (o.k === "askhelp") {
    var hq2 = o.q; p.askedAt = t;
    hq2.visitor = p;
    goTrip(p, t, "visit", hq2, aislePath(p.seat, p.side, new V3(hq2.side * 0.95, 0, hq2.seat.z + rand(-0.12, 0.12)), 0));
    p.trip.askHelp = o.g; p.trip.topic = o.topic;
  }
  else if (o.k === "visit") {
    var q = o.q, spot = q.remote ? q.spot.clone() : new V3(q.side * 0.95, 0, q.seat.z + rand(-0.12, 0.12));
    q.visitor = p;
    goTrip(p, t, "visit", q, aislePath(p.seat, p.side, spot, 0));
    p.trip.care = !!o.care; p.trip.owe = !!o.owe; p.trip.waited = !!o.waited; p.trip.appt = !!o.appt; p.trip.report = !!o.report; p.trip.delegate = !!o.delegate;
    if (o.owe) p.owe = null;
    if (o.waited) p.waitFor = null;
    if (o.delegate) { p.delegated = (p.delegated || 0) + 1; p.delegatedAt = t; }
  } else if (o.k === "request") {
    var L = BY.luis;
    if (Math.abs(L.z - p.z) < 2.2 || R() < 0.3) {
      var rd = rand(8, 9.5);
      startAct(p, "turn", t, rd, L); startAct(L, "turn", t, rd, p);
      startChat(p, L, t, rd + 0.4, makeRequest(p, t));
    } else {
      L.visitor = p;
      goTrip(p, t, "visit", L, aislePath(p.seat, p.side, new V3(L.side * 0.95, 0, L.seat.z + rand(-0.12, 0.12)), 0));
      p.trip.request = true;
    }
  } else if (o.k === "talk") {
    /* close friends drift into casual talk and turn their chairs round */
    var cas = aff(p, o.q) >= 2 && R() < 0.65;
    /* the news of the day can come up here when this chat shows its bubbles (its length follows the lines) */
    chatter.room = !p.guest && !o.q.guest && !chats.some(function(c){ return c.bubbles; }) ? 3 : 0;
    var lines = chatter(p, o.q, t, cas); chatter.room = 0;
    /* friends sometimes agree on a break later, and keep it */
    if (cas && !lines.news && !p.appt && !o.q.appt && !p.remote && !o.q.remote && DAY.h > 9 && DAY.h < 15 && !lunchNow(p) && R() < 0.18) {
      var ah = Math.ceil((DAY.h + rand(0.6, 1.4)) * 4) / 4;
      if (ah > 11.75 && ah < 13.6) ah = 13.75;
      lines = [choose(["Break together at " + fmtH(ah) + "? I'm going to need it.", "Coffee at " + fmtH(ah) + "? My treat.", "Walk to the kitchen at " + fmtH(ah) + "?"]),
        choose(["Deal. " + fmtH(ah) + " it is.", "Yes! Come get me.", "It's a date lol"]), choose(["Don't let me forget!", "Perfect."])];
      lines.casual = true;
      p.appt = { with:o.q, h:ah, lead:true }; o.q.appt = { with:p, h:ah, lead:false };
    }
    var roll = !p.walker && !o.q.walker && R() < 0.5 && !(rollAt(p, t) > 0);
    var dur = Math.max(10, 0.9 + lines.length * LINE_GAP) + (roll ? 3 : 0);
    if (roll) { rollOver(p, o.q, 0, t); p.rollEnd = t + dur - 1.5; }
    startAct(p, "turn", t, dur, o.q); startAct(o.q, "turn", t, dur, p);
    p.act.casual = o.q.act.casual = !!lines.casual || roll;
    startChat(p, o.q, t + (roll ? 2.5 : 0), dur + 0.4 - (roll ? 2.5 : 0), lines);
  }
}
/* reactions: somebody says something, a neighbour comes over to help with a spill */
function reactTo(kind, p, t, ep){
  var w = nearestSitter(ep.x, ep.z, p);
  if (!w || w.remote || homeNow(w)) return;
  if (kind === "cat" && R() < 0.8) sayLater(w, choose(["Aww, a cat!", "Is that a cat? Best meeting ever.", "Hi kitty!", "The cat is the real boss there."]), t + 2.4, 2.6);
  else if (kind === "chair") sayLater(w, choose(["Whoa, you okay?", "Careful there!", "Nice save!"]), t + 1.6, 2.4);
  else if (kind === "spill" && Math.abs(w.seat.z - p.seat.z) < 3.2) { w.helpAt = t + 3; w.helpFor = p; NAPS[w.idx] = 0; sayLater(w, choose(["Oh no! Hang on.", "I've got napkins, one sec."]), t + 1.6, 2.4); }
}
/* director: who looks where. Calm people look around more, focused people barely look up.
   It also notices the weather and sends a neighbour over to help after a spill. */
function simPerceive(t, dt, glob){
  simPerceivePeople(t);
  if (!glob) return;
  if (POI.length && POI.some(function(o){ return t >= o.t1; })) POI = POI.filter(function(o){ return t < o.t1; });
  /* weather changes outside: somebody near a window notices */
  var wk = simWx(t).kind;
  if (perceive.wx !== wk) {
    var first = perceive.wx === undefined; perceive.wx = wk;
    if ((wk === "snow" || wk === "rain") && !OFFICE_DARK_NOW()) {
      var wz = R() < 0.5 ? 4.5 : -1.05, wp = new V3(-2.78, 2.1, wz);
      notice(wp, t + (first ? 15 : 0), 6, 0.7);
      var ws = nearestSitter(-2.2, wz);
      if (ws && !ws.remote) sayLater(ws, wk === "snow" ? choose(["Look, it's snowing!", "Snow! It's really coming down.", "Is that snow? Already?"]) : choose(["Oh, it started raining.", "Rain again. Glad I'm inside.", "Listen to that rain."]), t + (first ? 16 : 1.5), 3);
    }
  }
}
/* director: the people who took a step this second look up, shift in their chair, go and help */
function simPerceivePeople(t){
  for (var i = 0; i < PEOPLE.length; i++) {
    var p = PEOPLE[i];
    if (STEPS[i] !== t || p.remote || (p.guest && p.state === "gone")) continue;
    simStand(p, t);
    /* new standing times count for their next step */
    if (p.state === "sit" && !p.guest) simNap(p, t, SIM.DT);
    /* going over to help with a spill */
    if (p.helpAt && t > p.helpAt) {
      var q = p.helpFor; p.helpAt = 0; p.helpFor = null;
      if (q && p.state === "sit" && !p.trip && !p.chatWith && !p.answering && !p.visitor && q.state === "sit" && !q.visitor && !q.chatWith) {
        p.act = null; q.visitor = p;
        goTrip(p, t, "visit", q, aislePath(p.seat, p.side, new V3(q.side * 0.95, 0, q.seat.z + rand(-0.12, 0.12)), 0));
        p.trip.help = true;
      }
    }
  }
}
function perceive(){}
/* drawing: who looks where. Calm people look around more, focused people barely look up. A new choice every
   couple of seconds, made from the person, that moment and the world state only, so it is the same on every screen */
var _gzA = new V3(), _gzB = new V3();
function gazeChoose(p, t){
  var r = seeded(hmix(hmix(0x6a7e, p.idx + 1), Math.floor(t * 10)) % 2147483646 + 1); r();
  var calm = Math.min(1, (1 - (p.typeOn ? p.needs.focus : p.needs.focus * 0.5)) * mv(p).curious);
  if (p.dnd > t) calm *= 0.2;
  var ev = null, es = 0, me = posAt(p, t, _gzA);
  POI.forEach(function(o){ if (t > o.t1) return; var d = Math.hypot(o.pos.x - me.x, o.pos.z - me.z), sc = o.w * (1 - d / 9); if (sc > es) { es = sc; ev = o; } });
  if (ev && es > 0.15 && r() < 0.55 + 0.45 * es) return { pos:ev.pos };
  var wq = null, wd = 2.6;
  PEOPLE.forEach(function(q){ if (q === p || q.state !== "walk" || !visAt(q, t)) return; var d = posAt(q, t, _gzB).distanceTo(me); if (d < wd) { wd = d; wq = q; } });
  if (wq && r() < 0.2 + 0.6 * calm) return { who:wq };
  if (r() < 0.16 * calm) { var nbs = PEOPLE.filter(function(q){ return q !== p && Math.abs(q.z - p.z) < 2.0 && available(q); }); if (nbs.length) return { who:nbs[Math.floor(r() * nbs.length)] }; }
  return null;
}
function renderPerceive(t, dt){
  PEOPLE.forEach(function(p){
    if (p.remote) return;
    calibrate(p, t);
    var free = p.state === "sit" && p.root.visible && !p.chatWith && !p.answering && !(p.act && (p.act.n === "turn" || p.act.n === "answer" || p.act.n === "leanFire"));
    if (!free) p.gazeAt = null;
    else {
      var L = 2.3 + (p.idx % 4) * 0.35, win = Math.floor((t + p.idx * 0.77) / L);
      if (p.gazeWin !== win) { p.gazeWin = win; p.gazeAt = gazeChoose(p, win * L - p.idx * 0.77); }
    }
    var target = 0;
    /* nobody twists round to look behind them: anything further back than about 75 degrees is ignored */
    if (p.gazeAt && p.root.visible) { target = yawToPos(p, p.gazeAt.who ? p.gazeAt.who.root.position : p.gazeAt.pos); if (Math.abs(target) > 1.3) target = 0; }
    p.gazeYaw = lerp(p.gazeYaw || 0, target, 1 - Math.exp(-dt * 4.5));
  });
}
/* ---------- self calibration ----------
   Every body is different, so each person measures their own mesh once and corrects itself:
   seated, the lowest point of the seat area goes on top of the cushion (no chair through the body),
   then the shoes go on the floor; standing, the soles go on the floor. */
var _calV = new V3(), _calC = new V3(), SEAT_TOP = 0.5;
function lowestSkin(p, cx, cz, rad, ymin){
  var low = 9; p.rig.model.updateMatrixWorld(true);
  p.rig.model.traverse(function(o){
    if (!o.isSkinnedMesh || !o.visible) return;
    var n = o.geometry.attributes.position.count, st = Math.max(1, Math.floor(n / 1200));
    for (var i = 0; i < n; i += st) {
      o.getVertexPosition(i, _calV); _calV.applyMatrix4(o.matrixWorld);
      if (cx !== undefined && (Math.hypot(_calV.x - cx, _calV.z - cz) > rad || _calV.y < ymin)) continue;
      if (_calV.y < low) low = _calV.y;
    }
  });
  return low;
}
function calibrate(p, t){
  if (p.remote || !p.rig || !p.root.visible) return;
  var r = p.rig;
  /* measure only once the body has really been posed seated for a while (a few frames and 1.5 s): right after the
     page opens the skin can still be in its standing pose, and measuring then sank people into their chairs */
  if (p.state === "sit" && r.sit > 0.995) r.sitSince = r.sitSince || t; else r.sitSince = 0;
  if (frameNo < 12 || !r.sitSince || t - r.sitSince < 1.5) return;
  /* the seat height only looks at the hips, so crossed legs or a hand on the mouse do not spoil it; postures that move
     the hips (recline, sitting on the edge) and big acts still wait. The toe check after it needs a plain pose. */
  var hipsStill = !(p.posture && /recline|edge|lean|slouch|curl/i.test(p.posture)) && !(p.postCur && /recline|edge|lean|slouch|curl/i.test(p.postCur)) && !(p.act && /stand|turn|leanFire|stretch|yawn|answer/.test(p.act.n));
  var plain = !p.act && !p.postCur && !p.posture;
  if (p.state === "sit" && r.sit > 0.995 && (p.seatCal ? plain : hipsStill) && !(p.roll > 0.01) && p.chairG && (p.seatCal || 0) < 2 && t > (p.seatCalT || 0)) {
    if (!p.seatCal) {
      r.b.Hips.getWorldPosition(_calC);
      var lo = lowestSkin(p, _calC.x, _calC.z, 0.12, _calC.y - 0.3);
      /* a correction this big means the measure was wrong (pose not settled): try again later instead (0.18 was too
         tight: Erica needs 0.23 and stayed sunk all day) */
      if (lo < 1 && Math.abs(SEAT_TOP - lo) > 0.3) { p.seatCalT = t + 2; return; }
      if (lo < 1) p.seatFix = clamp((p.seatFix || 0) + SEAT_TOP - lo, -0.1, 0.35);
      p.seatCal = 1; p.seatCalT = t + 0.6;
    } else {
      var lf = lowestSkin(p);
      if (lf < 0.002 || lf > 0.03) p.toeAdj = clamp((p.toeAdj || 0) + 0.008 - lf, -0.1, 0.12);
      p.seatCal = 2;
    }
  }
  if (p.state === "sit" && p.standW >= 1 && r.sit < 0.01 && !p.footCal && !p.act) {
    var ls = lowestSkin(p);
    if (Math.abs(ls) > 0.006 && Math.abs(ls) < 0.2) p.footFix = (p.footFix || 0) + ls;
    p.footCal = true;
  }
  if (p.state === "walk" && r.sit < 0.01 && (r.walkW || 0) > 0.6 && !p.footCal) {
    var lw = lowestSkin(p);
    if (Math.abs(lw) > 0.006 && Math.abs(lw) < 0.2) p.footFix = (p.footFix || 0) + lw;
    p.footCal = true;
  }
}
function OFFICE_DARK_NOW(){ return darkTarget() > 0.5; }

/* ---------- agenda: every person starts the day with their own plan ----------
   Two pieces of work with a deadline (different every day), and for most a call at the desk.
   Deadlines make them focus and skip chats as the time gets close; finishing one lifts the mood. */
function planGoals(p, key){
  var hs = 0; for (var i = 0; i < p.id.length; i++) hs = (hs * 31 + p.id.charCodeAt(i)) % 100000;
  var r = seeded((key * 6271 + hs * 15485863) % 2147483646 + 1); r(); r();
  var pool = (PROFILE[p.id] && PROFILE[p.id].work || ["Working through my list"]).slice();
  var g1 = pool.splice(Math.floor(r() * pool.length), 1)[0], g2 = pool.length ? pool[Math.floor(r() * pool.length)] : g1;
  return { r:r, g1:g1, g2:g2 };
}
function makePlan(p){
  var d = DAY.d || worldDate(), key = d.getFullYear() * 1000 + d.getMonth() * 40 + d.getDate();
  var pg = planGoals(p, key), r = pg.r, g1 = pg.g1, g2 = pg.g2;
  var call = null;
  if (!p.walker && !p.remote && !p.guest && r() < 0.8) { var at = 9.5 + r() * 6; if (at > 11.8 && at < 13.6) at += 1.9; call = { at:at, dur:150 + r() * 150, done:false }; }
  p.plan = { goals:[{ label:g1, due:9.75 + r() * 1.5, done:false }, { label:g2, due:14 + r() * 2.2, done:false }], call:call, key:key };
  /* what they were on the last working day: worked out from that date, the same for every viewer */
  var yd = new Date(d.getFullYear(), d.getMonth(), d.getDate() - 1);
  while (yd.getDay() === 0 || yd.getDay() === 6) yd.setDate(yd.getDate() - 1);
  p.yday = planGoals(p, yd.getFullYear() * 1000 + yd.getMonth() * 40 + yd.getDate()).g2;
  return p.plan;
}
function planOf(p){ var key = dayKey(); return p.plan && p.plan.key === key ? p.plan : makePlan(p); }
function fmtH(h){ var hh = Math.floor(h), mm = Math.floor((h - hh) * 60 / 15) * 15; return (hh % 12 || 12) + ":" + (mm < 10 ? "0" : "") + mm; }
/* the goal on the table right now, and how urgent it is (0 relaxed, 1 due any minute) */
function goalNow(p){
  if (p.remote || p.guest) return null;
  var pl = planOf(p);
  for (var i = 0; i < pl.goals.length; i++) {
    var g = pl.goals[i];
    if (g.done) continue;
    var left = g.due - DAY.h;
    if (left <= 0) {
      /* only the director closes a goal (the screen and the chat panel just read it) */
      if (!SIM.on) continue;
      g.done = true;
      if (left > -0.3 && p.state === "sit" && visAt(p, WT())) {
        moodShift(p, 0.18, "I finally wrapped up " + g.label.charAt(0).toLowerCase() + g.label.slice(1));
        if (!p.act && !p.chatWith) { startAct(p, "fist", WT(), 2.2); if (R() < 0.5) sayLater(p, choose(["Done!!", "Finally!", "And... done.", "Yes! Off my list."]), WT() + 0.3, 2.4); }
        (p.memo = p.memo || []).push({ t:WT(), text:"I just wrapped up " + g.label.charAt(0).toLowerCase() + g.label.slice(1) + ". One less thing." });
        if (g.from && !p.report) p.report = { to:g.from, label:g.label, at:WT() + rand(20, 90) };
        p.workNow = null;
      }
      continue;
    }
    if (i > 0 && left > 4) return null;
    return { g:g, urg:clamp(1 - left / 1.25, 0, 1) };
  }
  return null;
}
function goTrip(p, t, kind, target, path){
  if (p.standOn) standOff(p, t);
  p.trip = { kind:kind, target:target, path:path, back:false };
  p.act = null; p.typeOn = false;
  p.walkPhone = !p.guest && (kind === "coffee" || kind === "spot" || kind === "lunch") && R() < 0.15;
  /* stand up (0.6 s), then walk; if the aisle is busy they wait a moment on their feet */
  planWalk(p, p.trip, path, t + 0.6);
  setState(p, "up", t, p.trip.ts - t);
}
function setState(p, st, t, dur){ p.state = st; p.t0 = t; p.dur = dur; NAPS[p.idx] = 0; }
/* walk back to the desk from wherever the trip ended */
function startReturn(p, t){
  var tr = p.trip, from = p.state === "away" || !tr.path ? EXIT_SPOT.clone() : tr.path.pts[tr.path.pts.length - 1].clone();
  tr.back = true;
  if (tr.carry) tr.carry = null;
  if (tr.kind === "coffee") p.walkPhone = false;
  planWalk(p, tr, aislePath(from, 0, p.seat, p.side), t);
  setState(p, "walk", t, tr.ts - t + tr.w.D);
}

var HUDDLE = { next:0, on:null };
var BOSS_LINES = [
  ["Got a sec? I want to show you something.", "Sure, roll over.", "Look at these numbers.", "Oh, that's good.", "Let's share it with the team."],
  ["Can you look at this plan with me?", "Pull up a chair.", "This part, here.", "Hmm. Let's move it a week.", "Agreed."],
  ["Did you see the campaign results?", "Not yet. Show me.", "Right here.", "Okay, now I'm happy.", "Me too."],
  ["Quick sync before the next call?", "Perfect timing.", "Two things on my list.", "Go, I'm listening.", "Done. That was easy."]
];
function huddleTick(t, dt){
  var A = BY.allyson, E = BY.erica;
  if (!A || !E || !A.chairG) return;
  var H = HUDDLE.on;
  if (!H) {
    if (!HUDDLE.next) HUDDLE.next = t + rand(90, 200);
    if (t < HUDDLE.next || teamCallNow()) return;
    HUDDLE.next = t + rand(240, 540);
    if (!available(A) || !available(E) || A.act || E.act || lunchNow(A) || lunchNow(E)) return;
    var lines = choose(BOSS_LINES), dur = 3.5 + lines.length * LINE_GAP + 2;
    HUDDLE.on = H = { t0:t, dur:dur, lines:lines, talk:false };
    rollStart(A, new V3(E.seat.x, 0, E.seat.z + 0.78), t);
    A.decideAt = E.decideAt = t + dur + 3;
    A.cal.next = Math.max(A.cal.next, t + dur + 5); E.cal.next = Math.max(E.cal.next, t + dur + 5);
  }
  var u = t - H.t0;
  if (u > H.dur - 2.5) rollStop(A, t);
  if (!H.talk && u > 2.6) {
    H.talk = true;
    var scr = deskPt(E, 0, 1.0, -1.0);
    startAct(A, "screen", t, H.dur - 4, null); A.act.pt = scr;
    startAct(E, "screen", t, H.dur - 4, null); E.act.pt = scr;
    startChat(A, E, t, H.dur - 3.5, H.lines.slice());
  }
  if (u > H.dur) HUDDLE.on = null;
}
/* a point in someone's desk space, in the world (static: it does not depend on what has been drawn) */
function deskPt(q, x, y, z){ q.deskGroup.updateWorldMatrix(true, false); return q.deskGroup.localToWorld(new V3(x, y, z)); }
/* drawing: the chair follows rollAt (a person can roll over to someone else's spot and roll back home) */
var _rollW = new V3(), _rollS = new V3();
function rollUpdate(p, t){
  if (!p.chairG || !p.chairBase) return;
  p.roll = rollAt(p, t);
  var racing = p.race && t >= p.race.t0 && t <= p.race.t4;
  if (racing) p.roll = 1;
  if (!p.roll && !p.rollWas) return;
  p.rollWas = p.roll > 0;
  p.rollOff = p.rollOff || new V3();
  if (p.rollTo && p.roll && !racing) p.rollOff.set(p.rollTo.x - p.seat.x, 0, p.rollTo.z - p.seat.z).multiplyScalar(p.roll);
  else p.rollOff.set(0, 0, 0);
  if (racing) p.rollOff.add(raceOff(p, t, _raceD));
  _rollW.copy(p.deskGroup.localToWorld(_rollS.copy(p.chairBase))).add(p.rollOff);
  p.chairG.position.copy(p.deskGroup.worldToLocal(_rollW));
}
function rollOver(p, q, gap, t){
  var d = new V3(p.seat.x - q.seat.x, 0, p.seat.z - q.seat.z), L = d.length() || 1;
  /* keep a normal talking distance: knees and chairs never touch */
  rollStart(p, q.seat.clone().add(d.multiplyScalar(Math.min(L, gap || 1.1) / L)), t === undefined ? WT() : t);
}

/* ---------- everyday life: errands, rituals, shared moments ---------- */
function dayKey(){ var d = DAY.d || worldDate(); if (d === dayKey.d) return dayKey.k; dayKey.d = d; dayKey.k = d.getFullYear() * 1000 + d.getMonth() * 40 + d.getDate(); return dayKey.k; }
var WIN_LABEL = "Looking out the window for a minute";
/* walk to a spot, stand there a while (with an optional act or a little script), walk back */
function goSpot(p, t, spot, face, stay, label, act, onArrive, onLeave){
  goTrip(p, t, "spot", null, aislePath(p.seat, p.side, spot, 0));
  var tr = p.trip; tr.face = face; tr.stay = stay; tr.label = label; tr.stayAct = act; tr.onArrive = onArrive; tr.onLeave = onLeave;
  return tr;
}
function idleAtDesk(q){ return q && !q.remote && !q.guest && available(q) && !q.act && !lunchNow(q) && !homeNow(q) && !q.trip; }
/* yawns and stretches are catching */
function catchAct(p, name, t){
  PEOPLE.forEach(function(q){ if (q !== p && idleAtDesk(q) && Math.hypot(q.seat.x - p.seat.x, q.seat.z - p.seat.z) < 2.3 && R() < 0.35) startAct(q, name, t + rand(1.5, 3.2), name === "yawn" ? 2.6 : undefined); });
}
function catchLaugh(p, t){
  PEOPLE.forEach(function(q){ if (q !== p && !q.remote && q.state === "sit" && visAt(q, WT()) && Math.hypot(q.seat.x - p.seat.x, q.seat.z - p.seat.z) < 2.3 && R() < 0.2) { q.laughUntil = t + 1.5; q.smileUntil = t + 2.5; } });
}
function lifeWindow(p, t){ goSpot(p, t, new V3(choose([-0.55, 0.55]), 0, -2.85), new V3(-2.9, 1.9, -1.6), rand(18, 35), WIN_LABEL, "gazeup"); }
function lifeStretch(p, t){ var tr = goSpot(p, t, new V3(p.side * 0.95, 0, p.seat.z + 0.35), new V3(0, 1, p.seat.z + 0.35), 7, "Stretching my back", "stretch"); }
/* now and then someone walks over to the photo TV above Carla and watches the mission photos for a bit (at most 2 at a time) */
var TV_LABEL = "Watching the mission photos";
function lifeTv(p, t){
  var taken = PEOPLE.filter(function(q){ return q.trip && q.trip.label === TV_LABEL; }).map(function(q){ return q.trip.tvZ; });
  var free = [2.15, 3.15].filter(function(z){ return taken.indexOf(z) < 0; });
  if (!free.length) return false;
  var z = choose(free), tr = goSpot(p, t, new V3(-0.45, 0, z), new V3(-2.79, 2.0, 2.65), rand(14, 28), TV_LABEL, "gazeup", function(q, ta){
    if (R() < 0.45) sayLater(q, choose(["Ha, I remember that one.", "Who took this one?", "That's a good one.", "I still need to do that mission.", "Okay, that photo is great.", "How did they get that?"]), ta + 1.5, 2.6);
  });
  tr.tvZ = z; return true;
}
function lifePhoneWalk(p, t){
  var z = choose([-2.8, -2.3, 5.0]);
  goSpot(p, t, new V3(rand(-0.25, 0.25), 0, z), new V3(rand(-2, 2), 0, z + rand(-2, 2)), rand(35, 75), "Taking a call", "call");
}
/* the printers: send it, walk over, sometimes it jams */
function lifePrint(p, t){
  var pr = LIFE.printers.filter(function(x){ return !x.job; }); if (!pr.length) return;
  pr = choose(pr); p.printNeed = 0;
  var jam = R() < 0.13;
  pr.job = { p:p, t0:t, jam:jam };
  var tr = goSpot(p, t, pr.spot.clone(), pr.g.position, jam ? 16 : 4.5, jam ? "Fighting with the printer" : "Grabbing a printout", null, function(q, t2){
    if (jam) { frustrate(q, t2, "the printer jammed on me", 0.65); sayLater(q, choose(["Of course it jammed.", "Paper jam. Again.", "Why. Every time.", "Okay printer, we can do this the easy way..."]), t2 + 0.5, 2.8); sayLater(q, choose(["Got it!", "Fixed. I'm basically IT now lol", "There we go."]), t2 + 13, 2.4); }
  }, function(q){ pr.job = null; pr.sheet.visible = false; q.carryPaper = true; });
  if (jam) tr.seq = [[0.3, "facepalm", 2.6], [3.2, "fixprinter", 9], [12.6, "fist", 2]];
}
function lifeTreat(p, t){
  p.hadTreat = true;
  goSpot(p, t, LIFE.counter.spot.clone().add(new V3(rand(-0.15, 0.15), 0, 0)), LIFE.counter.g.position, rand(6, 10), "Grabbing a cookie", "eat", function(q, t2){
    if (R() < 0.4) sayLater(q, choose(["Oh these are good.", "Just one. Okay, two.", "Who made these?? Amazing", "Cookie break!"]), t2 + 1.5, 2.6);
  });
}
var TREATS = { on:false, day:0, until:0 };
var PLYTIX = { on:false, next:0, until:0, lastAt:0 };
var BOXEV = { day:0, next:0, on:false };
/* ---------- a fireplace box to move: twice a day a big box shows up in the middle of the office, two minutes
   later 4 people get up, take a corner each, lift it together and carry it out to the hallway (the meetings way).
   They are back about 3 minutes later. The box has its own path; each carrier walks at a fixed spot next to it, so
   the four turn together. Everything follows the director and the clock, so every screen sees the same carry. */
var CARRY = { day:-1, slots:[], k:0, cur:null }, CARRY_LIVE = true;
var CARRY_G; /* built with the room (no value here: the room is built first) */
var CARRY_B0 = new V3(0, 0, 1.8), CARRY_V = WALK_V * 0.6, CARRY_Y = 0.8, CARRY_FLOOR = 0.25;
var CARRY_PATH = makePath([CARRY_B0.clone(), new V3(0, 0, 6.65), new V3(6.8, 0, 7.0)]);
/* side (+1: on the box's left), how far along the box (+ front) */
var CARRY_OFF = [[1, 0.33], [-1, 0.33], [1, -0.33], [-1, -0.33]], CARRY_SIDE = 0.45, CARRY_HALF = 0.21, CARRY_TWIST = -0.6;
var _cbA = new V3(), _cbB = new V3();
/* the box turns smoothly at the corner: it faces along the path between a point behind it and one ahead */
function carryHeadAt(d){ along(CARRY_PATH, d - 0.55); _cbA.copy(tmpPos); along(CARRY_PATH, d + 0.55); _cbB.copy(tmpPos); return Math.atan2(_cbB.x - _cbA.x, _cbB.z - _cbA.z); }
function carrierAt(c, d, out){
  var h = carryHeadAt(d); along(CARRY_PATH, d);
  var fx = Math.sin(h), fz = Math.cos(h), lx = Math.cos(h), lz = -Math.sin(h);
  return out.set(tmpPos.x + lx * c.s * CARRY_SIDE + fx * c.a, 0, tmpPos.z + lz * c.s * CARRY_SIDE + fz * c.a);
}
/* box height: on the floor, then lifted in a second and a bit */
function carryYAt(t){ var C = CARRY.cur; if (!C || !C.lift || t < C.lift) return CARRY_FLOOR; return lerp(CARRY_FLOOR, CARRY_Y, ease(clamp((t - C.lift) / 1.1, 0, 1))); }
function carryD(t){ var C = CARRY.cur; return C && C.w ? walkD(C.w, t - C.ts) : 0; }
function carrySlots(dk){
  if (CARRY.day === dk) return;
  CARRY.day = dk; CARRY.slots = []; CARRY.k = 0;
  /* twice a day, late morning and mid afternoon (it was 10 a day, Luis found it too much, 24 Nov) */
  for (var k = 0; k < 3 && CARRY_LIVE; k++) { var r = wrng("carry", dk * 16 + k); CARRY.slots.push(([9.25, 11.9, 14.25][k] + r() * 0.6) * 3600); }
  /* ?carry=1: one right away, to look at it (this screen only) */
  if (/[?&]carry=1/.test(location.search || "")) { var tz = torontoAt(WORLD_NOW()); CARRY.slots.unshift(tz.h * 3600 + tz.mi * 60 + tz.s + 25); }
}
function carryTick(t, dk){
  carrySlots(dk);
  var C = CARRY.cur;
  if (!C) {
    while (CARRY.k < CARRY.slots.length && t > CARRY.slots[CARRY.k] + 900) CARRY.k++;
    var at = CARRY.slots[CARRY.k];
    if (at === undefined || t < at || DAY.closed || GAME.cur || DRILL.cur) return;
    CARRY.k++;
    C = CARRY.cur = { appear:t, call:t + (/[?&]carry=1/.test(location.search || "") ? 8 : 120), ph:"wait", team:[], lift:0, ts:0, w:null };
    var seen = shuffle(PEOPLE.filter(function(q){ return idleAtDesk(q); }))[0];
    if (seen) sayLater(seen, choose(["Another fireplace box just came in.", "Oh, a new box. That one goes to the warehouse.", "Box delivery! That's a big one."]), t + 3, 3);
    return;
  }
  if (C.ph === "wait") {
    if (t < C.call) return;
    if (teamCallNow() || GAME.cur) { C.call = t + 60; return; }
    /* anyone at the desk and free (whatever small thing they are doing stops) */
    var pool = shuffle(PEOPLE.filter(function(q){ return !q.remote && !q.guest && q.state === "sit" && !q.trip && !(q.busyUntil > t) && visAt(q, t) && !q.chatWith && !q.visitor && !q.answering && !lunchNow(q) && !homeNow(q) && !(q.act && (q.act.plan || q.act.n === "vcall")); }));
    if (pool.length < 4) { if (t - C.appear > 1500) CARRY.cur = null; else C.call = t + 45; return; }
    C.team = pool.slice(0, 4); C.ph = "gather"; C.gatherAt = t;
    C.team.forEach(function(q, k){
      var o = CARRY_OFF[k], sp = carrierAt({ s:o[0], a:o[1] }, 0, new V3());
      q.carrySlot = k; q.act = null; q.typeOn = false; q.decideAt = t + 400;
      goSpot(q, t + 1 + k * 1.4, sp, sp.clone().add(new V3(0, 0, 1)), 900, "Helping move a fireplace box", null, null, null);
    });
    sayLater(C.team[0], choose(["Can I get three hands with this box?", "Okay, who's helping me with the box?", "That box isn't going to move itself. Who's in?"]), t + 0.6, 3);
    sayLater(C.team[1], choose(["Coming!", "I got you.", "On my way."]), t + 3.6, 2.2);
    sayLater(C.team[2], choose(["Me too.", "Let's do it.", "Count me in."]), t + 6, 2.2);
    return;
  }
  if (C.ph === "gather") {
    var there = function(q){ return q.state === "stay" && q.trip && q.trip.kind === "spot"; };
    if (!C.team.every(there) && t - C.gatherAt < 150) return;
    /* whoever is still on the way goes back to the desk; the others lift */
    C.team = C.team.filter(function(q){ if (there(q)) return true; if (q.trip) q.trip.stay = 0.1; return false; });
    if (!C.team.length) { CARRY.cur = null; return; }
    C.lift = t + 1.2; C.ts = t + 2.6; C.w = walkPlan(CARRY_PATH, CARRY_V); C.ph = "carry";
    C.team.forEach(function(q){
      var o = CARRY_OFF[q.carrySlot || 0];
      q.act = null;
      q.trip = { kind:"carry", target:null, path:CARRY_PATH, back:false, carry:{ s:o[0], a:o[1] }, w:C.w, ts:C.ts };
      q.pace = CARRY_V / (WALK_V * (q.k || 1));
      setState(q, "walk", t, C.ts - t + C.w.D);
    });
    sayLater(C.team[0], choose(["Okay, on three. One, two, three!", "Ready? Lift!", "Lift with your legs, everyone. Go!"]), t + 0.2, 2.4);
    if (C.team[1]) sayLater(C.team[1], choose(["Got it!", "Oof, it's heavy.", "Okay, okay, got it."]), t + 3, 2.2);
    if (C.team[2]) sayLater(C.team[2], choose(["Watch the corner!", "Slowly, slowly.", "Almost there."]), C.ts + 6.5, 2.2);
    return;
  }
  if (C.ph === "carry" && t > C.ts + C.w.D + 1) CARRY.cur = null;
}
window.__carry = function(){ var C = CARRY.cur; return { slots:CARRY.slots.map(function(x){ return fmtH(x / 3600); }), k:CARRY.k, ph:C && C.ph, team:C ? C.team.map(function(q){ return q.id + ":" + q.state; }) : [] }; };
/* the next world second the carry needs the director */
function carryDue(T, next){
  if (CARRY.day !== dayKey()) return next;
  var C = CARRY.cur;
  if (C) return C.ph === "wait" ? Math.max(C.call, next) : C.ph === "gather" ? next : Math.max(next, C.ts + C.w.D + 1.001);
  var at = CARRY.slots[CARRY.k];
  return at === undefined ? Infinity : Math.max(at, next);
}
/* drawing: the box at world time t */
/* a paper coffee cup for the toast: white, a brown sleeve and a lid */
var TOAST_CUP_G = null;
function makeToastCup(){
  if (!TOAST_CUP_G) {
    TOAST_CUP_G = new T.Group();
    add(G.cyl, M("#f4f1ea", { roughness:0.7 }), 0.036, 0.1, 0.036, 0, 0, 0, TOAST_CUP_G, false);
    add(G.cyl, M("#9a6b43", { roughness:0.85 }), 0.038, 0.04, 0.038, 0, -0.005, 0, TOAST_CUP_G, false);
    add(G.cyl, M("#E31837", { roughness:0.5 }), 0.038, 0.012, 0.038, 0, 0.055, 0, TOAST_CUP_G, false);
  }
  var g = TOAST_CUP_G.clone(); g.traverse(function(o){ o.userData.dyn = true; }); g.visible = false; scene.add(g);
  return g;
}
function carryDraw(t){
  if (!CARRY_G) return;
  var C = CARRY.cur;
  if (!C || t < C.appear) { CARRY_G.visible = false; return; }
  var d = carryD(t), h = carryHeadAt(d);
  along(CARRY_PATH, d);
  CARRY_G.position.set(tmpPos.x, carryYAt(t), tmpPos.z); CARRY_G.rotation.y = h;
  CARRY_G.visible = tmpPos.x < 4.55; /* gone between the front and the back carriers, so it never floats alone */
}
/* the arms: two bone IK, both hands on the box (the near hand on its side, the far hand across on the top edge) */
var _ia = new V3(), _ib = new V3(), _ic = new V3(), _id = new V3(), _ie = new V3(), _ip = new V3(), _iu = new V3(), _it = new V3(), _ipole = new V3();
function aimW(bone, child, dirW){
  if (!bone || !child) return;
  _a.setFromMatrixPosition(bone.matrixWorld); _b.setFromMatrixPosition(child.matrixWorld);
  _d.subVectors(_b, _a).normalize(); _t.copy(dirW).normalize();
  _q.setFromUnitVectors(_d, _t);
  bone.matrixWorld.decompose(_dp, _wq, _ds); _wq.premultiply(_q);
  bone.parent.matrixWorld.decompose(_dp, _pq, _ds);
  bone.quaternion.copy(_pq.invert().multiply(_wq));
  bone.updateMatrixWorld(true);
}
function armIK(A, B, C, target, pole){
  if (!A || !B || !C) return;
  _ia.setFromMatrixPosition(A.matrixWorld); _ib.setFromMatrixPosition(B.matrixWorld); _ic.setFromMatrixPosition(C.matrixWorld);
  var l1 = _ia.distanceTo(_ib), l2 = _ib.distanceTo(_ic);
  _id.subVectors(target, _ia);
  var d = clamp(_id.length(), 0.05, (l1 + l2) * 0.995); _id.normalize();
  var a = (l1 * l1 - l2 * l2 + d * d) / (2 * d), hh = Math.sqrt(Math.max(0, l1 * l1 - a * a));
  _ip.copy(pole).addScaledVector(_id, -pole.dot(_id)).normalize();
  _ie.copy(_ia).addScaledVector(_id, a).addScaledVector(_ip, hh);
  aimW(A, B, _iu.subVectors(_ie, _ia));
  _ib.setFromMatrixPosition(B.matrixWorld);
  _iu.copy(_ia).addScaledVector(_id, d).sub(_ib);
  aimW(B, C, _iu);
}
var _ctA = new V3(), _ctB = new V3();
var _eb = new V3(), _em = new V3(), _ep = new V3(), _et = new V3(), _epole = new V3();
var _sh = new V3(), _sc = new V3(), _sp = new V3(), _sf = new V3(), SELFIE_PHONE_G = null;
/* a real size phone for the selfie: dark back with a red Dimplex case edge and a camera bump, held up by the hand */
function selfiePhone(){
  if (!SELFIE_PHONE_G) {
    SELFIE_PHONE_G = new T.Group();
    add(G.box, M("#c8102e", { roughness:0.5 }), 0.078, 0.152, 0.012, 0, 0, 0, SELFIE_PHONE_G, false);
    add(G.box, M("#17191d", { roughness:0.35, metalness:0.3 }), 0.07, 0.144, 0.004, 0, 0, -0.006, SELFIE_PHONE_G, false);
    add(G.box, new T.MeshBasicMaterial({ color:0x9fd3ff, toneMapped:false }), 0.066, 0.138, 0.002, 0, 0, 0.0065, SELFIE_PHONE_G, false);
    add(G.cyl, M("#0d0e10", { roughness:0.2 }), 0.012, 0.004, 0.012, -0.02, 0.05, -0.009, SELFIE_PHONE_G, false).rotation.x = Math.PI / 2;
  }
  var g = SELFIE_PHONE_G.clone(); g.traverse(function(o){ o.userData.dyn = true; }); g.visible = false; scene.add(g); return g;
}
function poseHandIK(p, t, a){
  var w = bump(t - a.t0, 0, a.dur, 0.6); if (w < 0.02) return;
  var b = p.rig.b;
  b.Head.getWorldPosition(_sh);
  /* in the character's own frame: x left, y up, z forward */
  if (a.n === "selfie") _sp.set(-0.16, 0.14, 0.48); else _sp.set(-0.15, 0.0, 0.1);
  _sp.applyQuaternion(_rq); _sh.add(_sp);
  b.RightHand.getWorldPosition(_sc); _sc.lerp(_sh, w);
  _epole.set(-0.8, -0.6, -0.3).applyQuaternion(_rq);
  armIK(b.RightArm, b.RightForeArm, b.RightHand, _sc, _epole);
  /* the phone screen faces the face; the peace hand points up */
  if (a.n === "selfie") aimW(b.RightHand, b.RightHandMiddle1, _sp.set(0, 1, 0));
  else aimW(b.RightHand, b.RightHandMiddle1, _sp.set(0, 1, 0.1));
  if (a.n === "selfie") {
    if (!p.selfiePhone) p.selfiePhone = selfiePhone();
    var ph = p.selfiePhone; ph.visible = w > 0.3 && p.root.visible;
    if (ph.visible) {
      b.RightHand.getWorldPosition(_sc); b.RightHandMiddle1.getWorldPosition(_sf); ph.position.copy(_sc).lerp(_sf, 0.8);
      /* the screen (+z) faces the face */
      b.Head.getWorldPosition(_sh); _sh.y += 0.08; ph.lookAt(_sh);
    }
  }
}
function eatArm(p, t, a){
  var u = t - a.t0, w = bump(u, 0, a.dur, 0.45), dr = eatDrink(p, t);
  if (w < 0.05 || dr > 0.01) return;
  var b = p.rig.b, lift = biteLift(p, u);
  p.lunchBox.getWorldPosition(_eb); _eb.y += 0.1;
  b.Head.getWorldPosition(_em);
  /* in front of the mouth: forward from the head, a little down */
  _ep.set(0, -0.07, 0.14).applyQuaternion(_rq); _em.add(_ep);
  _et.copy(_eb).lerp(_em, lift);
  _epole.set(-0.7, -1, -0.2).applyQuaternion(_rq);
  armIK(b.RightArm, b.RightForeArm, b.RightHand, _et, _epole);
}
function carryArms(p, t){
  var tr = p.trip, c = tr.carry, b = p.rig.b, d = walkD(tr.w, t - tr.ts), h = carryHeadAt(d);
  along(CARRY_PATH, d);
  var cx = tmpPos.x, cz = tmpPos.z, y = carryYAt(t), fx = Math.sin(h), fz = Math.cos(h), lx = Math.cos(h) * c.s, lz = -Math.sin(h) * c.s;
  /* bend toward the box while it is low */
  var low = clamp((CARRY_Y - y) / (CARRY_Y - CARRY_FLOOR), 0, 1);
  if (low > 0.01 && b.Spine1) { b.Spine1.rotation.x += 0.45 * low; b.Spine1.updateMatrixWorld(true); }
  /* the body leans a touch away from the weight */
  if (b.Spine1) { b.Spine1.rotation.z += 0.05 * c.s * (1 - low); b.Spine1.updateMatrixWorld(true); }
  var near = c.s > 0 ? "Right" : "Left", far = c.s > 0 ? "Left" : "Right";
  /* the chest turns toward the box (the legs keep walking forward) and both hands go on its side:
     the near hand a little behind, the far hand reaching across in front */
  var tw = CARRY_TWIST * c.s * (1 - 0.5 * low);
  if (b.Spine1) yawBone(b.Spine1, tw * 0.55);
  if (b.Spine2) yawBone(b.Spine2, tw * 0.45);
  _ipole.set(lx * 0.9 - fx * 0.3, -0.6, lz * 0.9 - fz * 0.3);
  _ctA.set(cx + lx * (CARRY_HALF + 0.02) + fx * (c.a - 0.07), y - 0.06, cz + lz * (CARRY_HALF + 0.02) + fz * (c.a - 0.07));
  armIK(b[near + "Arm"], b[near + "ForeArm"], b[near + "Hand"], _ctA, _ipole);
  _iu.set(-lx, -0.2, -lz); aimW(b[near + "Hand"], b[near + "HandMiddle1"], _iu);
  _ipole.set(-lx * 0.2 + fx * 0.2, -1, -lz * 0.2 + fz * 0.2);
  _ctB.set(cx + lx * (CARRY_HALF + 0.02) + fx * (c.a + 0.2), y + 0.02, cz + lz * (CARRY_HALF + 0.02) + fz * (c.a + 0.2));
  armIK(b[far + "Arm"], b[far + "ForeArm"], b[far + "Hand"], _ctB, _ipole);
  _iu.set(-lx, -0.2, -lz); aimW(b[far + "Hand"], b[far + "HandMiddle1"], _iu);
}
/* ---------- the team gets together in the hallway: 4 times a day between 10:00 and 15:00 (not over lunch), one of
   each, in a different order every day: a chat in a circle, product trivia, a group stretch and a coffee toast.
   Everyone at the office gets up, they stand in a ring in the aisle, do it for a minute or so, and go back. */
var GAME = { day:-1, slots:[], k:0, cur:null };
var GAME_KINDS = ["chat", "trivia", "stretch", "toast", "chat", "trivia"], GAME_C = new V3(0, 0, 3.5);
var GAME_LABEL = { chat:"Chatting with the team in the hallway", trivia:"Trivia in the hallway", stretch:"Group stretch in the hallway", toast:"Coffee toast with the team" };
window.__game = function(){ var G2 = GAME.cur; return { slots:GAME.slots.map(function(x){ return fmtH(x.at / 3600) + " " + x.kind; }), k:GAME.k, ph:G2 && G2.ph, kind:G2 && G2.kind, team:G2 ? G2.team.map(function(q){ return q.id + ":" + q.state; }) : [] }; };
function gameSlots(dk){
  if (GAME.day === dk) return;
  GAME.day = dk; GAME.slots = []; GAME.k = 0;
  var r = wrng("game", dk), order = GAME_KINDS.slice();
  for (var i = order.length - 1; i > 0; i--) { var j = Math.floor(r() * (i + 1)), x = order[i]; order[i] = order[j]; order[j] = x; }
  [9.4, 10.2, 11.25, 13.35, 14.4, 15.6].forEach(function(h, i){ GAME.slots.push({ at:(h + r() * 0.25) * 3600, kind:order[i] }); });
  /* ?game=1 (or ?game=trivia...): one right away, to look at it (this screen only) */
  var qg = /[?&]game=(\w+)/.exec(location.search || "");
  if (qg) { var tz = torontoAt(WORLD_NOW()); GAME.slots.unshift({ at:tz.h * 3600 + tz.mi * 60 + tz.s + 20, kind:GAME_KINDS.indexOf(qg[1]) >= 0 ? qg[1] : "chat" }); }
}
var GAME_TEST = /[?&]game=/.test(location.search || "");
function gameFree(q, t){ return !q.remote && !q.guest && q.state === "sit" && !q.trip && !(q.busyUntil > t) && visAt(q, t) && !q.answering && (GAME_TEST || !lunchNow(q)) && !homeNow(q) && !(q.act && (q.act.plan || q.act.n === "vcall")) && !(rollAt(q, t) > 0.01) && !q.chatWith; }
/* someone from the ring, picked by the director */
function gamePick(G2, not){ var L = G2.team.filter(function(q){ return q !== not && q.state === "stay"; }); return L.length ? L[Math.floor(R() * L.length)] : null; }
var GAME_CHAT = [
  ["Okay, quick break. How's everyone's week going?", "Busy, but good busy.", "Same. The weeks fly by lately.", "Friday will be here before we know it."],
  ["Anyone doing anything fun this weekend?", "Family dinner, then the couch.", "I'm finally putting up the tree.", "Already? Love it."],
  ["Has anyone tried the new place across the street?", "The sandwiches are huge.", "We should do a team lunch there.", "Next week, let's book it."],
  ["What's everyone watching these days?", "I just started a new series. No sleep.", "Send me the name!", "Same, I need something new."]
];
/* the trivia bank: 3 questions per round, 2 rounds a day. The bank is shuffled once (the same order on every screen)
   and each round takes the next 3, so nothing repeats for about 3 weeks of workdays. [question, answer, reaction] */
var GAME_TRIVIA = [
  ["Which of our flames uses real water mist?", "Opti-myst!", "Correct! Point for you."],
  ["Which fireplace line has the most realistic logs and flame?", "Revillusion!", "Yes! Easy one."],
  ["What do we always fix first, the site or Plytix?", "Plytix first, always.", "You've been listening!"],
  ["Which of our brands is the one from Quebec?", "Convectair!", "Exactly."],
  ["Which of our brands started in Washington State?", "Cadet!", "Yes, out west."],
  ["What does BTU stand for?", "British Thermal Unit.", "Look at you, engineer."],
  ["How many watts in one kilowatt?", "A thousand.", "Too easy lol"],
  ["What city is our office in?", "Cambridge, Ontario.", "Correct, home sweet home."],
  ["What's the capital of Canada?", "Ottawa!", "Yes! Not Toronto lol"],
  ["How many provinces does Canada have?", "Ten!", "And three territories. Nice."],
  ["What's the smallest province in Canada?", "Prince Edward Island.", "Correct!"],
  ["Which Canadian province has the most people?", "Ontario!", "Yes, that's us."],
  ["What's the tallest mountain in Canada?", "Mount Logan!", "Wow, nobody gets that one."],
  ["How many Great Lakes are there?", "Five!", "Correct, and we're close to two of them."],
  ["Which Great Lake is the smallest by area?", "Lake Ontario.", "Yes! Our own lake."],
  ["What year did Canada become a country?", "1867.", "Correct, Confederation!"],
  ["Which animal is on the Canadian nickel?", "A beaver!", "Yes, the classic."],
  ["What's on the Canadian loonie?", "A loon!", "That's why it's called that lol"],
  ["What's the national winter sport of Canada?", "Hockey!", "Obviously."],
  ["What's the most popular Christmas song ever sold?", "White Christmas, Bing Crosby.", "Correct! Old but gold."],
  ["In Home Alone, where are the McCallisters flying to?", "Paris!", "Yes! And they forgot Kevin."],
  ["How many reindeer pull Santa's sleigh, with Rudolph?", "Nine!", "Correct, Rudolph leads."],
  ["Which country gave London the Trafalgar Square Christmas tree every year?", "Norway!", "Yes, every year since 1947."],
  ["In the song, what did my true love give me on the fifth day?", "Five golden rings!", "Everyone sang that in their head lol"],
  ["What's the name of the Grinch's dog?", "Max!", "Yes! Best character."],
  ["Which plant do people kiss under at Christmas?", "Mistletoe!", "Correct, careful in the office lol"],
  ["What holiday drink is made with milk, eggs and nutmeg?", "Eggnog!", "Yes, love it or hate it."],
  ["Who wrote A Christmas Carol?", "Charles Dickens.", "Correct!"],
  ["In Elf, what does Buddy put on his spaghetti?", "Maple syrup!", "Yes, and candy lol"],
  ["What's the shortest day of the year called?", "The winter solstice.", "Correct, December 21 this year."],
  ["What temperature is the same in Celsius and Fahrenheit?", "Minus forty.", "Yes! Hope we never feel it."],
  ["At what temperature does water freeze in Fahrenheit?", "32 degrees.", "Correct!"],
  ["What's the hottest planet in the solar system?", "Venus!", "Yes, not Mercury. Tricky one."],
  ["How many planets in the solar system?", "Eight.", "Correct, sorry Pluto."],
  ["What's the largest ocean?", "The Pacific.", "Yes!"],
  ["What's the longest river in the world?", "The Nile.", "Correct, the Amazon is close."],
  ["How many continents are there?", "Seven.", "Yes!"],
  ["What's the largest country in the world?", "Russia.", "Correct, Canada is second!"],
  ["Which country has the most lakes?", "Canada!", "Yes! More than every other country together."],
  ["How many bones in the adult human body?", "206.", "Correct, science people!"],
  ["What's the hardest natural material?", "Diamond.", "Yes!"],
  ["What gas do plants breathe in?", "Carbon dioxide.", "Correct."],
  ["What's H2O?", "Water lol", "Free point."],
  ["What's the chemical symbol for gold?", "Au.", "Yes!"],
  ["Who painted the Mona Lisa?", "Leonardo da Vinci.", "Correct!"],
  ["How many strings on a standard guitar?", "Six.", "Yes!"],
  ["Which band sang Bohemian Rhapsody?", "Queen!", "Correct, now it's stuck in my head."],
  ["Which singer is known as the Queen of Pop?", "Madonna.", "Yes!"],
  ["Which Canadian singer sang My Heart Will Go On?", "Celine Dion!", "Yes, from Quebec."],
  ["Which Canadian rapper started on Degrassi?", "Drake!", "Correct lol"],
  ["Which Canadian singer was discovered on YouTube as a kid?", "Justin Bieber.", "Yes, from Stratford, right next door."],
  ["Which Canadian singer sang Summer of '69?", "Bryan Adams!", "Correct, now we all have it stuck lol"],
  ["What's the most watched sport event in the US every year?", "The Super Bowl.", "Yes!"],
  ["How many players on a hockey team on the ice, with the goalie?", "Six.", "Correct!"],
  ["How many points is a touchdown worth?", "Six.", "Yes!"],
  ["Who invented basketball, and where was he from?", "James Naismith, from Ontario!", "Yes!! Love that one."],
  ["Which city has the CN Tower?", "Toronto!", "Too easy."],
  ["How many minutes in a day?", "1,440.", "Wow, quick math."],
  ["How many hours in a week?", "168.", "Correct!"],
  ["Which planet has the most moons?", "Saturn.", "Yes, it passed Jupiter."],
  ["What's the fastest land animal?", "The cheetah.", "Correct!"],
  ["What's the largest mammal?", "The blue whale.", "Yes!"],
  ["How many legs does a spider have?", "Eight.", "Correct!"],
  ["What do bees make?", "Honey!", "Yes, and they work harder than us lol"],
  ["Which fruit has its seeds on the outside?", "Strawberry!", "Correct!"],
  ["What's the main ingredient in guacamole?", "Avocado!", "Yes, now I'm hungry."],
  ["Which country is pizza from?", "Italy!", "Yes, pineapple debate later lol"],
  ["Which country is sushi from?", "Japan!", "Correct."],
  ["What's poutine made of?", "Fries, cheese curds and gravy.", "Yes! Best Canadian food."],
  ["Which Canadian chain is famous for the double double?", "Tim Hortons!", "Obviously lol"],
  ["What's a Timbit?", "A donut hole from Tim's.", "Correct!"],
  ["Which famous Canadian treat has a coconut base and custard layer?", "Nanaimo bars!", "Yes! From BC."],
  ["How many sides does a hexagon have?", "Six.", "Correct!"],
  ["What's the square root of 144?", "Twelve.", "Yes!"],
  ["What's 15% of 200?", "Thirty.", "Correct, good tip math."],
  ["What does www stand for?", "World Wide Web.", "Yes!"],
  ["What does PDF stand for?", "Portable Document Format.", "Correct, we make enough of them lol"],
  ["What does SEO stand for?", "Search Engine Optimization.", "Yes, marketing team!"],
  ["What does CTA mean on a web page?", "Call to action.", "Correct!"],
  ["What does RGB stand for?", "Red, green, blue.", "Yes, designers know."],
  ["What does CMYK stand for, the K part?", "Key, it's the black.", "Wow, correct!"],
  ["Which company makes the iPhone?", "Apple!", "Free point."],
  ["Which year did the first iPhone come out?", "2007.", "Correct!"],
  ["What's the most visited website in the world?", "Google.", "Yes!"],
  ["Which social network has the little blue bird logo, the old one?", "Twitter!", "Correct, now it's X."],
  ["Which movie has the line, I'll be back?", "The Terminator.", "Yes! Arnold."],
  ["Which movie won the first Oscar for Best Animated Feature?", "Shrek!", "Correct! Nobody knows that."],
  ["What's the name of the snowman in Frozen?", "Olaf!", "Yes, some people are worth melting for."],
  ["In which movie does Tim Allen accidentally become Santa?", "The Santa Clause!", "Yes!"],
  ["Which film has a bus that can't go under 50 miles an hour?", "Speed!", "Correct, Keanu."],
  ["Which TV show has a coffee shop called Central Perk?", "Friends!", "Yes, could it BE any easier lol"],
  ["Which TV office is in Scranton?", "The Office, Dunder Mifflin.", "Correct, that's us without the paper."],
  ["Which show has the Upside Down?", "Stranger Things.", "Yes!"],
  ["What's the name of the coffee size between tall and venti at Starbucks?", "Grande.", "Correct!"]
];
function triviaRound(){
  /* which round: the workday number since Dec 10, 2026, and the 1st or 2nd trivia of today */
  var d = SIM.day || {}, days = Math.round((Date.UTC(d.y || 2026, (d.mo || 12) - 1, d.d || 10) - Date.UTC(2026, 11, 10)) / 864e5);
  var tn = Math.max(0, GAME.slots.slice(0, GAME.k).filter(function(x){ return x.kind === "trivia"; }).length - 1);
  if (!triviaRound.order) { var r = seeded(20261210), o = GAME_TRIVIA.map(function(x, i){ return i; }); for (var i = o.length - 1; i > 0; i--) { var j = Math.floor(r() * (i + 1)), x = o[i]; o[i] = o[j]; o[j] = x; } triviaRound.order = o; }
  var o2 = triviaRound.order, N = o2.length, k0 = ((days * 2 + tn) * 3) % N, out = [];
  for (var n = 0; n < 3; n++) out.push(GAME_TRIVIA[o2[((k0 + n) % N + N) % N]]);
  return out.map(function(qa, n){ return [["Trivia time! ", "Next one. ", "Last question. "][n] + qa[0], qa[1], qa[2]]; });
}
var GAME_TOAST = ["To a great week, everyone!", "To the best team in the building!", "To all the boxes we moved today!", "To coffee, the real MVP!"];
/* the script of each activity: [seconds after it starts, what happens] */
function gameScript(G2, t){
  var S = [], k = G2.kind, host = G2.host, all = function(fn){ G2.team.forEach(function(q){ if (q.state === "stay") fn(q); }); };
  var laugh = function(t2){ all(function(q){ if (R() < 0.7) { q.laughUntil = t2 + 1.5; q.smileUntil = t2 + 3; } }); };
  if (k === "chat") {
    var L = choose(GAME_CHAT);
    S.push([1, function(t2){ sayLater(host, L[0], t2, 3.2); }]);
    for (var i = 1; i < L.length; i++) (function(line, at){ S.push([at, function(t2){ var q = gamePick(G2, host); if (q) sayLater(q, line, t2, 3); }]); })(L[i], 1 + i * 4.5);
    S.push([20, laugh]);
    var L2 = GAME_CHAT.filter(function(x){ return x !== L; }), M = L2.length ? choose(L2) : L;
    S.push([24, function(t2){ var q = gamePick(G2, host); if (q) sayLater(q, M[0], t2, 3.2); }]);
    for (var i2 = 1; i2 < M.length; i2++) (function(line, at){ S.push([at, function(t2){ var q = gamePick(G2, host); if (q) sayLater(q, line, t2, 3); }]); })(M[i2], 24 + i2 * 4.5);
    S.push([44, laugh]);
    S.push([47, function(t2){ var q = gamePick(G2, host); if (q) sayLater(q, choose(["We should do this more often.", "Okay, that was fun.", "Same time tomorrow?"]), t2, 3); }]);
    S.push([51, function(t2){ sayLater(host, "Okay, back to it. Good chat, team!", t2, 3); }]);
    S.push([55, null]);
  } else if (k === "trivia") {
    var Q = triviaRound();
    Q.forEach(function(qa, n){
      var b = 1 + n * 12;
      S.push([b, function(t2){ sayLater(host, qa[0], t2, 3.6); }]);
      S.push([b + 4.6, function(t2){ var q = gamePick(G2, host); if (q) { sayLater(q, qa[1], t2, 2.6); startAct(q, "fist", t2 + 0.2, 1.8); } }]);
      S.push([b + 8, function(t2){ sayLater(host, qa[2], t2, 2.8); laugh(t2); }]);
    });
    var TE = Math.max(40, 1 + Q.length * 12);
    S.push([TE, function(t2){ sayLater(host, "And that's the trivia! Not bad, team.", t2, 3); laugh(t2); }]);
    S.push([TE + 4, function(t2){ var q = gamePick(G2, host); if (q) sayLater(q, choose(["Who's keeping score?", "I want a prize lol", "Harder questions next time!"]), t2, 2.8); }]);
    S.push([TE + 8, function(t2){ sayLater(host, choose(["Next week, harder ones. Promise.", "Prize is bragging rights.", "Okay, back to work, product experts."]), t2, 3); }]);
    S.push([Math.max(55, TE + 12), null]);
  } else if (k === "stretch") {
    S.push([1, function(t2){ sayLater(host, "Okay, everyone. Stretch break! Arms up.", t2, 3.2); }]);
    S.push([3.5, function(t2){ all(function(q){ startAct(q, "stretch", t2, 5); }); }]);
    S.push([8, function(t2){ var q = gamePick(G2, host); if (q) sayLater(q, "Oh, my back needed that.", t2, 2.6); }]);
    S.push([9.5, function(t2){ sayLater(host, "Now lean to each side.", t2, 2.6); }]);
    S.push([10.5, function(t2){ all(function(q){ startAct(q, "sidebend", t2, 7); }); }]);
    S.push([18, function(t2){ sayLater(host, "Arms open, and turn.", t2, 2.6); }]);
    S.push([19, function(t2){ all(function(q){ startAct(q, "twist", t2, 7); }); }]);
    S.push([26.5, function(t2){ sayLater(host, "Last one, march on the spot!", t2, 2.6); }]);
    S.push([27.5, function(t2){ all(function(q){ startAct(q, "march", t2, 7); }); }]);
    S.push([31, function(t2){ var q = gamePick(G2, host); if (q) sayLater(q, "Okay, I'm awake now lol", t2, 2.6); laugh(t2); }]);
    S.push([36, function(t2){ sayLater(host, "Bonus round! Arms up one more time.", t2, 2.8); }]);
    S.push([37, function(t2){ all(function(q){ startAct(q, "stretch", t2, 5); }); }]);
    S.push([43, function(t2){ sayLater(host, "And twist, slowly.", t2, 2.6); }]);
    S.push([44, function(t2){ all(function(q){ startAct(q, "twist", t2, 6); }); }]);
    S.push([48, function(t2){ var q = gamePick(G2, host); if (q) sayLater(q, "We should do this every day.", t2, 2.8); laugh(t2); }]);
    S.push([52, function(t2){ sayLater(host, "Great job, everyone. Back to the desks!", t2, 2.8); }]);
    S.push([55, null]);
  } else {
    S.push([1, function(t2){ sayLater(host, "Coffee toast! Everyone grab your cup.", t2, 3); }]);
    S.push([5, function(t2){ sayLater(host, choose(GAME_TOAST), t2, 3); }]);
    S.push([3, function(t2){ all(function(q){ startAct(q, "toast", t2 + R() * 0.5, 13); }); }]);
    S.push([7.6, function(t2){ var q = gamePick(G2, host); if (q) sayLater(q, "Cheers!", t2, 2); }]);
    S.push([8.4, function(t2){ var q = gamePick(G2, host); if (q) sayLater(q, "Cheers!!", t2, 2); laugh(t2); }]);
    S.push([14, function(t2){ var q = gamePick(G2, host); if (q) sayLater(q, "Best coffee break of the week.", t2, 2.8); }]);
    S.push([19, function(t2){ var q = gamePick(G2, host); if (q) sayLater(q, choose(["What's everyone drinking?", "Who made this coffee? It's good.", "Is this decaf? Be honest."]), t2, 2.8); }]);
    S.push([23, function(t2){ var q = gamePick(G2, host); if (q) sayLater(q, choose(["Hazelnut, don't judge.", "Black, like my mood on Mondays lol", "Tea, actually. Shh."]), t2, 2.8); laugh(t2); }]);
    S.push([28, function(t2){ var q = gamePick(G2, host); if (q) sayLater(q, choose(["Any good news this week?", "Who has weekend plans?", "Did anyone see the game last night?"]), t2, 2.8); }]);
    S.push([32, function(t2){ var q = gamePick(G2, host); if (q) sayLater(q, choose(["The new PDPs are live!", "Hockey, all weekend.", "Yes! What a finish."]), t2, 2.8); }]);
    S.push([37, function(t2){ sayLater(host, "One more! To Friday, wherever it is.", t2, 3); }]);
    S.push([38, function(t2){ all(function(q){ startAct(q, "toast", t2 + R() * 0.5, 8); }); }]);
    S.push([41, function(t2){ var q = gamePick(G2, host); if (q) sayLater(q, "Cheers!", t2, 2); laugh(t2); }]);
    S.push([47, function(t2){ sayLater(host, "Okay team, back to it!", t2, 2.6); }]);
    S.push([50, null]);
  }
  G2.script = S.map(function(e){ return { at:t + e[0], fn:e[1] }; });
}
function gameTick(t, dk){
  gameSlots(dk);
  var G2 = GAME.cur;
  if (!G2) {
    while (GAME.k < GAME.slots.length && t > GAME.slots[GAME.k].at + 1200) GAME.k++;
    var sl = GAME.slots[GAME.k];
    if (!sl || t < sl.at || DAY.closed) return;
    /* a box waiting on the floor does not stop it (the box waits for them); a box being carried does */
    if (teamCallNow() || DRILL.cur || (CARRY.cur && CARRY.cur.ph !== "wait")) return;
    var team = PEOPLE.filter(function(q){ return gameFree(q, t); });
    if (team.length < 3) return;
    GAME.k++;
    /* Luis and Allyson join in but never lead it */
    var leads = team.filter(function(q){ return q.id !== "luis" && q.id !== "allyson"; });
    if (!leads.length) return;
    G2 = GAME.cur = { kind:sl.kind, team:team, ph:"gather", t0:t, host:leads[Math.floor(R() * leads.length)] };
    var n = team.length;
    team.forEach(function(q, i){
      var a = (i + 0.5) / n * Math.PI * 2, sp = new V3(GAME_C.x + 0.55 * Math.sin(a), 0, GAME_C.z + 1.05 * Math.cos(a));
      q.act = null; q.typeOn = false; q.decideAt = t + 600;
      goSpot(q, t + 0.5 + R() * 3, sp, GAME_C, 900, GAME_LABEL[sl.kind], null, null, null);
    });
    var opener = { chat:["Hallway break, everyone! Come chat.", "Quick team huddle in the hallway!"], trivia:["Trivia break! Everyone in the hallway.", "Who's up for a quick trivia?"], stretch:["Stretch break! Everyone up.", "Time to stretch, team. Hallway!"], toast:["Coffee toast in the hallway, bring your cups!", "Everyone, grab your coffee. Quick toast!"] }[sl.kind];
    sayLater(G2.host, choose(opener), t + 0.4, 3);
    return;
  }
  if (G2.ph === "gather") {
    var there = G2.team.filter(function(q){ return q.state === "stay"; }).length;
    if (there < G2.team.length && t - G2.t0 < 70) return;
    G2.ph = "on";
    if (G2.host.state !== "stay") { var hs = G2.team.filter(function(q){ return q.state === "stay" && q.id !== "luis" && q.id !== "allyson"; }); if (hs.length) G2.host = hs[0]; }
    gameScript(G2, t);
    return;
  }
  if (G2.ph === "on") {
    while (G2.script.length && G2.script[0].at <= t) {
      var e = G2.script.shift();
      if (e.fn) e.fn(t);
      else {
        /* the end: everyone heads back, a little apart */
        G2.team.forEach(function(q, i){
          if (q.state === "stay" && q.trip && q.trip.kind === "spot") setState(q, "stay", t, 0.4 + i * 0.7);
          else if (q.trip && q.trip.kind === "spot") q.trip.stay = 0.1;
        });
        GAME.cur = null; return;
      }
    }
  }
}
function gameDue(T, next){
  if (GAME.day !== dayKey()) return next;
  var G2 = GAME.cur;
  if (G2) return G2.ph === "gather" ? next : G2.script.length ? Math.max(next, G2.script[0].at) : next;
  var sl = GAME.slots[GAME.k];
  return !sl ? Infinity : T < sl.at ? sl.at : next;
}
/* ---------- fire drill, every other workday: the alarm light flashes, someone calls it, everyone at the office walks out
   in a line through the hallway (the meetings way), waits outside about 5 minutes and comes back after the all clear.
   The days and times come from the month (keyed), so every screen sees the same drill. ?drill=1 runs one now. */
var DRILL = { mkey:-1, plan:{}, cur:null }, DRILL_LIVE = true;
var DRILL_G; /* built with the room */
var DRILL_TEST = /[?&]drill=1/.test(location.search || "");
function drillPlan(){
  var d = SIM.day || { y:2026, mo:1, d:1 }, mk = d.y * 100 + d.mo;
  if (DRILL.mkey === mk) return DRILL.plan;
  DRILL.mkey = mk; DRILL.plan = {};
  var days = [], n = new Date(d.y, d.mo, 0).getDate();
  for (var i = 1; i <= n; i++) {
    var wd = new Date(d.y, d.mo - 1, i).getDay(), key = d.y + "-" + ("0" + d.mo).slice(-2) + "-" + ("0" + i).slice(-2);
    if (wd > 0 && wd < 6 && !HOLIDAYS[key]) days.push(i);
  }
  /* every other workday, once, at a random time of the workday (9:00 to 4:30) */
  var r = wrng("drill", mk), off = r() < 0.5 ? 0 : 1;
  days.forEach(function(dd, k){ var at = (9 + r() * 7.5) * 3600; if (k % 2 === off) DRILL.plan[dd] = at; });
  return DRILL.plan;
}
window.__drill = function(){ var pl = drillPlan(); return Object.keys(pl).map(function(d){ return d + " " + fmtH(pl[d] / 3600); }); };
function drillAtToday(){
  if (DRILL_TEST) { if (DRILL.testAt === undefined) { var tz = torontoAt(WORLD_NOW()); DRILL.testAt = tz.h * 3600 + tz.mi * 60 + tz.s + 20; } return DRILL.testAt; }
  if (!DRILL_LIVE) return undefined;
  var pl = drillPlan(); return SIM.day ? pl[SIM.day.d] : undefined;
}
function drillTick(t){
  var D = DRILL.cur;
  if (!D) {
    var at = drillAtToday();
    if (at === undefined || DRILL.doneDay === dayKey() || t < at || t > at + 1800 || DAY.closed) return;
    if (teamCallNow() || GAME.cur || (typeof ITFIX !== "undefined" && ITFIX.cur) || (CARRY.cur && CARRY.cur.ph !== "wait")) return;
    var team = PEOPLE.filter(function(q){ return !q.remote && !q.guest && q.state === "sit" && !q.trip && !(q.busyUntil > t) && visAt(q, t) && !(q.act && q.act.n === "vcall"); });
    if (team.length < 2) return;
    DRILL.doneDay = dayKey();
    /* the ones nearest the hallway go first, so they leave in a line */
    team.sort(function(a, b){ return b.seat.z - a.seat.z; });
    D = DRILL.cur = { t0:t, team:team, clear:t + 300 + team.length * 3 };
    var caller = team.filter(function(q){ return q.id === "erica" || q.id === "allyson"; })[0] || team[0];
    sayLater(caller, choose(["Fire drill, everyone! Leave your things and head out.", "That's the fire alarm. Drill time, let's go!", "Fire drill! Out through the hallway, please."]), t + 1.5, 3.2);
    team.forEach(function(q, i){
      q.act = null; q.typeOn = false; q.decideAt = t + 900;
      goTrip(q, t + 3 + i * 2.2, "drill", null, aislePath(q.seat, q.side, EXIT_SPOT, 0));
    });
    var others = team.filter(function(q){ return q !== caller; });
    if (others[0]) sayLater(others[0], choose(["Again? Okay, okay.", "At least it's not raining.", "Saving my file first. Done!"]), t + 5.5, 2.6);
    if (others[1]) sayLater(others[1], choose(["Coming!", "Grabbing my coat!", "Right behind you."]), t + 8, 2.4);
    return;
  }
  if (t > D.clear + 240) DRILL.cur = null;
}
function drillDue(T, next){
  var D = DRILL.cur;
  if (D) return Math.max(next, D.clear + 240.001);
  var at = drillAtToday();
  if (at === undefined || DRILL.doneDay === dayKey()) return Infinity;
  return T < at ? at : next;
}
/* the alarm light by the hallway: flashes red for the first minute of the drill */
function drillDraw(t){
  if (!DRILL_G) return;
  var D = DRILL.cur, on = !!D && t >= D.t0 && t < D.t0 + 60;
  DRILL_G.visible = on;
  drillAlarm(on, t, D);
  if (on) DRILL_G.userData.lamp.material.emissiveIntensity = (Math.floor((t - D.t0) * 2.5) % 2) ? 0.15 : 2.2;
}
/* ---------- a mission selfie: about 3 times a workday two people meet in the aisle, stand side by side facing the
   room, one holds the phone up, the other leans in with a peace sign, they check the photo and go back. ?selfie=1 runs
   one now (this screen only). */
var SELFIE = { day:-1, slots:[], k:0, cur:null }, SELFIE_LIVE = true, SELFIE_TEST = /[?&]selfie=1/.test(location.search || "");
window.__selfie = function(){ var C = SELFIE.cur; return { slots:SELFIE.slots.map(function(x){ return fmtH(x / 3600); }), k:SELFIE.k, ph:C && C.ph, team:C ? C.team.map(function(q){ return q.id + ":" + q.state; }) : [] }; };
function selfieSlots(dk){
  if (SELFIE.day === dk) return;
  SELFIE.day = dk; SELFIE.slots = []; SELFIE.k = 0;
  var r = wrng("selfie", dk);
  if (SELFIE_LIVE) [8.6, 11.3, 14.6].forEach(function(h){ SELFIE.slots.push((h + r() * 0.6) * 3600); });
  if (SELFIE_TEST) { var tz = torontoAt(WORLD_NOW()); SELFIE.slots.unshift(tz.h * 3600 + tz.mi * 60 + tz.s + 20); }
}
function selfieTick(t, dk){
  selfieSlots(dk);
  var C = SELFIE.cur;
  if (!C) {
    while (SELFIE.k < SELFIE.slots.length && t > SELFIE.slots[SELFIE.k] + 1500) SELFIE.k++;
    var at = SELFIE.slots[SELFIE.k];
    if (at === undefined || t < at || DAY.closed || teamCallNow() || GAME.cur || DRILL.cur || RACE.cur || TOSS.cur || (CARRY.cur && CARRY.cur.ph !== "wait")) return;
    var free = shuffle(PEOPLE.filter(function(q){ return !q.remote && !q.guest && q.state === "sit" && !q.trip && !(q.busyUntil > t) && visAt(q, t) && !q.chatWith && !q.visitor && !q.answering && (SELFIE_TEST || !lunchNow(q)) && !(q.act && (q.act.plan || q.act.n === "vcall")); }));
    var askers = free.filter(function(q){ return q.id !== "luis" && q.id !== "allyson"; });
    if (free.length < 2 || !askers.length) return;
    SELFIE.k++;
    var A = askers[0], B = free.filter(function(q){ return q !== A; }).sort(function(x, y){ return Math.abs(x.z - A.z) - Math.abs(y.z - A.z); })[0];
    /* side by side in the aisle, facing the room's open corner (toward the usual camera) */
    var cz = clamp((A.z + B.z) / 2, -0.6, 4.2), fx = Math.SQRT1_2, fz = Math.SQRT1_2, sx = 0.31 * Math.SQRT1_2, sz = -0.31 * Math.SQRT1_2;
    var spA = new V3(-sx, 0, cz - sz), spB = new V3(sx, 0, cz + sz);
    C = SELFIE.cur = { ph:"gather", t0:t, team:[A, B] };
    [[A, spA], [B, spB]].forEach(function(x, i){
      var q = x[0], sp = x[1];
      q.act = null; q.typeOn = false; q.decideAt = t + 300;
      goSpot(q, t + 0.5 + i * 1.2, sp, sp.clone().add(new V3(fx, 0, fz)), 300, "Taking a mission selfie", null, null, null);
    });
    sayLater(A, choose(["Quick, I need a picture for a mission!", "Mission selfie time, come here!", "Help me with a mission photo?"]), t + 0.4, 3);
    sayLater(B, choose(["Say no more!", "Let's do it.", "Only if I look good lol"]), t + 3.4, 2.6);
    return;
  }
  if (C.ph === "gather") {
    var there = C.team.every(function(q){ return q.state === "stay"; });
    if (!there && t - C.t0 < 90) return;
    if (!there) { C.team.forEach(function(q){ if (q.trip && q.trip.kind === "spot") { if (q.state === "stay") setState(q, "stay", t, 0.3); else q.trip.stay = 0.1; } }); SELFIE.cur = null; return; }
    C.ph = "pose"; C.t1 = t;
    startAct(C.team[0], "selfie", t + 0.6, 6.5);
    startAct(C.team[1], "peace", t + 1.0, 6);
    sayLater(C.team[0], choose(["Say Dimplex!", "Okay, smile!", "Three, two, one!"]), t + 1.6, 2.4);
    C.team.forEach(function(q){ q.smileUntil = t + 9; });
    return;
  }
  /* 3 Dec (Luis): at least a minute. They check the photo, retake it twice, then go back */
  if (C.ph === "pose" && t >= C.t1 + 8 && !C.retake) {
    C.retake = 1;
    var a0 = C.team[0], b0 = C.team[1], T1 = C.t1;
    C.rs = [[T1 + 8.5, function(){ sayLater(b0, choose(["Wait, let me see.", "Show me!", "How does it look?"]), WT(), 2.4); }],
      [T1 + 11.5, function(){ sayLater(a0, choose(["You blinked lol", "My hair is a mess. Again.", "The light is weird. One more."]), WT(), 2.6); }],
      [T1 + 15, function(){ startAct(a0, "selfie", WT() + 0.6, 6.5); startAct(b0, "peace", WT() + 1, 6); a0.smileUntil = b0.smileUntil = WT() + 9; sayLater(a0, choose(["Okay, take two!", "Again, big smiles!", "One more, ready?"]), WT() + 1.2, 2.4); }],
      [T1 + 24, function(){ sayLater(b0, choose(["Better?", "That one has to be good.", "Did we get it?"]), WT(), 2.4); }],
      [T1 + 27, function(){ sayLater(a0, choose(["Better. But let's do a funny one.", "Good one! Now a silly one.", "Nice. One more, make a face!"]), WT(), 2.6); }],
      [T1 + 30.5, function(){ startAct(a0, "selfie", WT() + 0.6, 6.5); startAct(b0, "fist", WT() + 1, 2.4); a0.smileUntil = b0.smileUntil = WT() + 9; sayLater(b0, choose(["Silly face!", "Ha! Okay, go!", "Peace out!"]), WT() + 1.2, 2.2); }],
      [T1 + 39, function(){ C.ph = "done0"; }]];
  }
  if (C.rs) while (C.rs.length && C.rs[0][0] <= t) C.rs.shift()[1]();
  if (C.ph === "done0") {
    C.ph = "done";
    sayLater(C.team[1], choose(["Let me see it!", "Send it to me!", "Okay, that one's a keeper."]), t, 2.6);
    sayLater(C.team[0], choose(["Sent for review!", "Perfect, uploading it now.", "Points incoming lol"]), t + 3, 2.6);
    C.team.forEach(function(q, i){ if (q.state === "stay") setState(q, "stay", t, 5 + i * 1.2); });
    SELFIE.cur = null;
  }
}
function selfieDue(T, next){
  if (SELFIE.day !== dayKey()) return next;
  var C = SELFIE.cur;
  if (C) return C.rs && C.rs.length ? Math.max(next, C.rs[0][0]) : C.ph === "pose" ? Math.max(next, C.t1 + 8.001) : C.ph === "done0" ? Math.max(next, T) : next;
  var at = SELFIE.slots[SELFIE.k];
  return at === undefined ? Infinity : T < at ? at : next;
}
/* ---------- chair race: every workday at 3 pm two people roll their chairs out to a start line in the aisle, someone
   calls it, they race to the far end, the winner celebrates and they roll back. They stay seated the whole time (hands on
   the armrests), the chair turns to face the race. ?race=1 runs one now (this screen only). */
var RACE = { day:-1, at:0, done:false, cur:null }, RACE_LIVE = true, RACE_TEST = /[?&]race=1/.test(location.search || "");
var RACE_Z0 = -0.75, RACE_Z1 = 4.35, RACE_LANE = 0.36;
window.__race = function(){ var C = RACE.cur; return { at:fmtH(RACE.at / 3600), done:RACE.done, ph:C && C.ph, team:C ? C.team.map(function(q){ return q.id; }) : [] }; };
function raceSlot(dk){
  if (RACE.day === dk) return;
  RACE.day = dk; RACE.done = false;
  if (RACE_TEST) { var tz = torontoAt(WORLD_NOW()); RACE.at = tz.h * 3600 + tz.mi * 60 + tz.s + 20; }
  else RACE.at = RACE_LIVE ? 15 * 3600 : 99 * 3600;
}
function raceEase(x){ x = clamp(x, 0, 1); return x * x * (3 - 2 * x); }
/* where a racer is at world time t, as an offset from the seat (pure: the plan and the clock) */
var _rc = new V3();
function raceOff(p, t, out){
  var R = p.race; out.set(0, 0, 0);
  if (!R || t < R.t0 || t > R.t4) return out;
  var seat = p.seat, start = R.start, fin = R.fin;
  /* out and back go along the aisle and turn in at the desk's row, never across the desks */
  if (!R.out) { var turn = new V3(start.x, 0, seat.z); R.out = makePath([seat.clone(), turn, start.clone()]); R.back = makePath([fin.clone(), turn.clone(), seat.clone()]); }
  if (t < R.t1) { along(R.out, R.out.L * raceEase((t - R.t0) / (R.t1 - R.t0))); _rc.copy(tmpPos); }
  else if (t < R.t2) _rc.copy(start);
  else if (t < R.t2 + R.dur) { var u = (t - R.t2) / R.dur; _rc.lerpVectors(start, fin, u < 0.5 ? 2 * u * u : 1 - Math.pow(-2 * u + 2, 2) / 2); }
  else if (t < R.t3) _rc.copy(fin);
  else { along(R.back, R.back.L * raceEase((t - R.t3) / (R.t4 - R.t3))); _rc.copy(tmpPos); }
  return out.subVectors(_rc, seat);
}
/* the chair turns to face down the aisle while racing, and back to the desk at the end */
function raceSwivel(p, t){
  var R = p.race; if (!R || t < R.t0 || t > R.t4) return null;
  var face = -p.side * Math.PI / 2, k = Math.min(raceEase((t - R.t0) / 1.5), 1 - raceEase((t - (R.t4 - 1.5)) / 1.5));
  return face * k;
}
function raceTick(t, dk){
  raceSlot(dk);
  var C = RACE.cur;
  if (!C) {
    if (RACE.done || t < RACE.at || t > RACE.at + 1800 || DAY.closed) return;
    if (teamCallNow() || GAME.cur || DRILL.cur || SELFIE.cur || TOSS.cur || (CARRY.cur && CARRY.cur.ph !== "wait")) return;
    var free = shuffle(PEOPLE.filter(function(q){ return !q.remote && !q.guest && q.state === "sit" && !q.trip && !(q.busyUntil > t) && visAt(q, t) && !q.chatWith && !q.visitor && !q.answering && !(rollAt(q, t) > 0) && !(q.act && (q.act.plan || q.act.n === "vcall")); }));
    var askers = free.filter(function(q){ return q.id !== "luis" && q.id !== "allyson"; });
    if (free.length < 2 || !askers.length) return;
    RACE.done = true;
    var A = askers[0], B = free.filter(function(q){ return q !== A; })[0];
    var r = wrng("race", dk), aWins = r() < 0.5, T0 = t + 4;
    C = RACE.cur = { team:[A, B], t0:T0, ph:"on", end:0 };
    [A, B].forEach(function(q, i){
      var lane = (i ? 1 : -1) * RACE_LANE, dur = (aWins === (i === 0)) ? 5.6 : 6.4;
      /* 3 Dec (Luis): at least a minute. Longer trash talk on the start line and a longer celebration at the finish */
      q.race = { t0:T0 + i * 0.6, t1:T0 + 4.5, t2:T0 + 24, dur:dur, t3:T0 + 24 + 6.4 + 18, t4:T0 + 24 + 6.4 + 18 + 6, start:new V3(lane, 0, RACE_Z0), fin:new V3(lane, 0, RACE_Z1) };
      q.act = { n:"race", t0:t, dur:q.race.t4 - t + 0.5, target:null, plan:true };
      q.typeOn = false; q.decideAt = q.race.t4 + 5; NAPS[q.idx] = 0;
    });
    C.end = Math.max(A.race.t4, B.race.t4);
    /* nobody else gets up while the chairs are in the aisle */
    PEOPLE.forEach(function(q){ if (q !== A && q !== B && q.state === "sit" && !q.remote && !q.guest) { q.decideAt = Math.max(q.decideAt || 0, C.end + 2); NAPS[q.idx] = 0; } });
    var win = aWins ? A : B, lose = aWins ? B : A;
    sayLater(A, choose(["Chair race! " + B.name + ", you in?", "It's 3 o'clock. Chair race, " + B.name + "?", "Okay " + B.name + ", rematch time. Chairs!"]), t + 0.3, 3);
    sayLater(B, choose(["You're on!", "Oh, it's on.", "Prepare to lose lol"]), t + 3.2, 2.4);
    var ref = PEOPLE.filter(function(q){ return q !== A && q !== B && !q.remote && !q.guest && q.state === "sit" && visAt(q, t); })[0] || A;
    sayLater(A, choose(["My chair is faster, just so you know.", "I oiled my wheels this morning.", "This chair was built for speed."]), T0 + 5.5, 2.8);
    sayLater(B, choose(["Your chair squeaks lol", "Talk is cheap. Roll.", "I've been training all week."]), T0 + 9, 2.8);
    sayLater(ref, choose(["Okay, rules: no pushing, no shortcuts.", "Clean race, people. No bumping.", "I'm the judge. My call is final."]), T0 + 12.4, 3);
    sayLater(A, choose(["Can I get a running start?", "What does the winner get?", "Is there a prize?"]), T0 + 16, 2.6);
    sayLater(ref, choose(["Bragging rights. That's it lol", "Winner picks the next lunch spot.", "Eternal glory."]), T0 + 18.6, 2.6);
    sayLater(ref, "Ready, set... GO!", T0 + 22, 2.4);
    var TF = T0 + 24 + 6.4;
    sayLater(win, choose(["Winner!", "Undefeated!", "Too easy lol"]), TF + 0.5, 2.6);
    sayLater(lose, choose(["Rematch tomorrow!", "My chair has a bad wheel lol", "I let you win."]), TF + 3, 2.6);
    sayLater(ref, choose(["Photo finish! But " + win.name + " wins.", "And the winner is... " + win.name + "!", "Clear win for " + win.name + "."]), TF + 6, 2.8);
    sayLater(lose, choose(["I want a replay.", "The floor was slippery on my side.", "Best of three tomorrow."]), TF + 9.4, 2.6);
    sayLater(win, choose(["Champion of the office, thank you thank you.", "Same time tomorrow?", "I'll sign autographs later lol"]), TF + 12.8, 2.8);
    sayLater(lose, choose(["Okay, back to the desks before someone sees us.", "Alright, roll back, champ.", "Fine. Back to work."]), TF + 16, 2.6);
    return;
  }
  if (t > C.end) { C.team.forEach(function(q){ q.race = null; }); RACE.cur = null; }
}
function raceDue(T, next){
  if (RACE.day !== dayKey()) return next;
  var C = RACE.cur;
  if (C) return Math.max(next, C.end + 0.001);
  if (RACE.done) return Infinity;
  return T < RACE.at ? RACE.at : T <= RACE.at + 1800 ? next : Infinity;
}
/* ---------- paper airplane: twice a workday someone throws a paper airplane across the aisle, it lands on the other
   desk, that person looks up, picks it up and throws it back. The flight is a pure function of the clock. ?plane=1 runs
   one now (this screen only). */
var PLANE = { day:-1, slots:[], k:0, cur:null }, PLANE_LIVE = true, PLANE_TEST = /[?&]plane=1/.test(location.search || ""), PLANE_G;
window.__goat = function(){ var L = goatLeader(); return { leader:L && L.id, pts:L && L.n, visible:!!(GOAT.g && GOAT.g.visible), open:goatCard }; };
window.__plane = function(){ var C = PLANE.cur; return { slots:PLANE.slots.map(function(x){ return fmtH(x / 3600); }), k:PLANE.k, cur:C ? C.a.id + ">" + C.b.id : null }; };
function planeSlots(dk){
  if (PLANE.day === dk) return;
  PLANE.day = dk; PLANE.slots = []; PLANE.k = 0;
  var r = wrng("plane", dk);
  if (PLANE_LIVE) [9.0, 11.6, 14.1].forEach(function(h){ PLANE.slots.push((h + r() * 0.8) * 3600); });
  if (PLANE_TEST) { var tz = torontoAt(WORLD_NOW()); PLANE.slots.unshift(tz.h * 3600 + tz.mi * 60 + tz.s + 15); }
}
/* the spot on a desk where the plane lands: in front of the person, on the desk top */
function planeDeskPt(q){ return new V3(q.seat.x + q.side * 0.42, 0.79, q.seat.z + 0.12); }
function planeHandPt(q){ return new V3(q.seat.x + q.side * 0.12, 1.22, q.seat.z); }
function planeTick(t, dk){
  planeSlots(dk);
  var C = PLANE.cur;
  if (!C) {
    while (PLANE.k < PLANE.slots.length && t > PLANE.slots[PLANE.k] + 1500) PLANE.k++;
    var at = PLANE.slots[PLANE.k];
    if (at === undefined || t < at || DAY.closed || teamCallNow() || GAME.cur || DRILL.cur || RACE.cur) return;
    var free = PEOPLE.filter(function(q){ return !q.remote && !q.guest && q.state === "sit" && !q.trip && !(q.busyUntil > t) && visAt(q, t) && !q.chatWith && !q.visitor && !q.answering && !(rollAt(q, t) > 0) && !(q.act && (q.act.plan || q.act.n === "vcall")); });
    /* a pair across the aisle, close in the row */
    var best = null, bd = 9;
    free.forEach(function(a){ if (a.id === "luis" || a.id === "allyson") return; free.forEach(function(b){ if (b.side === -a.side) { var d = Math.abs(a.z - b.z); if (d < bd) { bd = d; best = [a, b]; } } }); });
    if (!best || bd > 2.6) return;
    PLANE.k++;
    var A = best[0], B = best[1], T0 = t + 1;
    /* a neighbour who watches and keeps score (closest free person who is not A or B), optional */
    var W = null, wd = 4;
    free.forEach(function(q){ if (q === A || q === B) return; var d = Math.abs(q.z - A.z) + Math.abs(q.x - A.x) * 0.3; if (d < wd) { wd = d; W = q; } });
    var r = wrng("planeday", dk + "_" + PLANE.k), pick = function(arr){ return arr[Math.floor(r() * arr.length)]; };
    /* 3 Dec (Luis): every animation lasts at least a minute. Four throws (a rally, best of three) plus the talk after */
    var thr = [[A, B, 0], [B, A, 7.5], [A, B, 15.5], [B, A, 22.1]];
    C = PLANE.cur = { a:A, b:B, t0:T0, end:T0 + 62, fl:[] };
    thr.forEach(function(x){ var s0 = T0 + x[2]; C.fl.push({ f:[s0 + 0.55, s0 + 2.75], p0:planeHandPt(x[0]), p1:planeDeskPt(x[1]) }); });
    [A, B].concat(W ? [W] : []).forEach(function(q){ q.typeOn = false; q.decideAt = Math.max(q.decideAt || 0, T0 + 62); NAPS[q.idx] = 0; });
    C.script = [];
    thr.forEach(function(x, i){
      var s0 = T0 + x[2], thrower = x[0], catcher = x[1];
      C.script.push([s0, function(){ startAct(thrower, "throw", s0, 1.3); }]);
      C.script.push([s0 + 2.9, function(){ startAct(catcher, "turn", s0 + 2.9, i === 3 ? 30 : 4.2, thrower); }]);
    });
    if (W) C.script.push([T0 + 12.5, function(){ startAct(W, "turn", T0 + 12.5, 40, A); }]);
    C.script.push([T0 + 27.5, function(){ startAct(B, "turn", T0 + 27.5, 26, A); }]);
    C.script.sort(function(x, y){ return x[0] - y[0]; });
    var WN = W || B;
    sayLater(B, pick(["Hey! Incoming!", "Did you just... a paper airplane?", "Air mail, really? lol"]), T0 + 3.1, 2.8);
    sayLater(A, pick(["Bet you can't throw it back.", "Your move.", "That was a test flight."]), T0 + 5.2, 2.2);
    sayLater(B, pick(["Return to sender!", "Catch!", "Two can play this game."]), T0 + 7.2, 2.4);
    sayLater(A, pick(["Lucky throw.", "Okay, not bad.", "Ha! Nice one."]), T0 + 10.8, 2.6);
    if (W) sayLater(W, pick(["Best of three?", "I want to see that again.", "Do it again, I wasn't ready."]), T0 + 13, 2.4);
    sayLater(A, pick(["Watch this one, new wings.", "Round two.", "This is the good one."]), T0 + 14.6, 2.2);
    sayLater(B, pick(["Okay, now it's personal.", "Right on my keyboard lol", "Show off."]), T0 + 18.6, 2.6);
    sayLater(B, pick(["Last one, I promise.", "Coming back to you.", "Final throw."]), T0 + 21.4, 1.8);
    sayLater(A, pick(["Perfect landing lol", "Right in front of me. Respect.", "Okay, okay, you win."]), T0 + 25.4, 2.8);
    sayLater(WN, pick(["I'm keeping score, by the way. That's two each.", "Two to two. Tie.", "Judges say it's a tie."]), T0 + 29, 3.2);
    sayLater(A, pick(["Rematch at lunch?", "Tiebreaker tomorrow.", "Final round after lunch."]), T0 + 33, 2.8);
    sayLater(B, pick(["Deal. Bring your best plane.", "You're on.", "I'm practicing at home tonight lol"]), T0 + 36.4, 2.8);
    sayLater(WN, pick(["Can I play next time?", "I want in on the tournament.", "I'll make the trophy."]), T0 + 40.2, 2.8);
    sayLater(A, pick(["Sure, bring your own paper.", "Only if you fold your own plane.", "Tryouts are open lol"]), T0 + 43.6, 2.8);
    sayLater(B, pick(["Okay, back to work before someone sees us.", "Back to work, back to work.", "Alright, emails are waiting."]), T0 + 48, 3);
    sayLater(A, pick(["I'm keeping the plane, it's lucky now.", "This plane stays on my desk.", "Retiring this one as champion."]), T0 + 52, 3);
    sayLater(WN, pick(["Best meeting of the day lol", "That was the highlight of my morning.", "Ten out of ten, would watch again."]), T0 + 56, 3);
    return;
  }
  while (C.script.length && C.script[0][0] <= t) C.script.shift()[1]();
  if (t > C.end) PLANE.cur = null;
}
function planeDue(T, next){
  if (PLANE.day !== dayKey()) return next;
  var C = PLANE.cur;
  if (C) return Math.max(next, C.script.length ? C.script[0][0] : C.end + 0.001);
  var at = PLANE.slots[PLANE.k];
  return at === undefined ? Infinity : T < at ? at : next;
}
/* drawing: in the air on an arc, or resting on a desk */
var _pa = new V3(), _pb = new V3();
function planeFlight(a, b, f, t, out){
  var u = clamp((t - f[0]) / (f[1] - f[0]), 0, 1);
  out.lerpVectors(a, b, u); out.y += Math.sin(Math.PI * u) * 0.75 - u * u * 0.02;
  return u;
}
function planeDraw(t){
  if (!PLANE_G) return;
  var C = PLANE.cur;
  if (!C || !C.fl || t < C.fl[0].f[0] || t > C.end) { PLANE_G.visible = false; return; }
  PLANE_G.visible = true;
  for (var i = C.fl.length - 1; i >= 0; i--) {
    var F = C.fl[i];
    if (t < F.f[0]) continue;
    if (t >= F.f[1]) { PLANE_G.position.copy(F.p1); PLANE_G.rotation.set(0, Math.atan2(F.p1.x - F.p0.x, F.p1.z - F.p0.z), 0); return; }
    planeFlight(F.p0, F.p1, F.f, t, _pa); planeFlight(F.p0, F.p1, F.f, t + 0.03, _pb);
    PLANE_G.position.copy(_pa); PLANE_G.lookAt(_pb); PLANE_G.rotateZ(0.25 * Math.sin((t - F.f[0]) * 5));
    return;
  }
}
/* ---------- the fly: three times a workday (morning, around noon, around 3 pm, the exact minute changes every day) a fly buzzes around someone's head, lands on the desk twice, they swat it with a
   folder and miss both times, and it leaves on its own. Its path is a pure function of the clock. ?fly=1 runs one now
   (this screen only). */
var FLY = { day:-1, slots:[], k:0, cur:null }, FLY_LIVE = true, FLY_TEST = /[?&]fly=1/.test(location.search || ""), FLY_G, FLY_FOLDER;
window.__fly = function(){ var C = FLY.cur; return { slots:FLY.slots.map(function(x){ return fmtH(x / 3600); }), k:FLY.k, v:C && C.v.id, n:C && C.n && C.n.id, u:C ? +(WT() - C.t0).toFixed(1) : null, folder:!!(FLY_FOLDER && FLY_FOLDER.visible), fly:!!(FLY_G && FLY_G.visible) }; };
function flySlot(dk){
  if (FLY.day === dk) return;
  FLY.day = dk; FLY.slots = []; FLY.k = 0;
  var r = wrng("fly", dk);
  /* 8 Dec (Luis: the early morning was empty) selfie, plane, fly and box carry now start between 8:30 and 9:45 */
  /* morning 8:45 to 9:45, noon 12:00 to 13:15, afternoon 14:30 to 15:30 */
  if (FLY_LIVE) [[8.75, 1.0], [10.5, 0.9], [12, 1.25], [13.6, 0.7], [14.5, 1], [16, 0.4]].forEach(function(w){ FLY.slots.push((w[0] + r() * w[1]) * 3600); });
  if (FLY_TEST) { var tz = torontoAt(WORLD_NOW()); FLY.slots.unshift(tz.h * 3600 + tz.mi * 60 + tz.s + 15); }
}
function flyTick(t, dk){
  flySlot(dk);
  var C = FLY.cur;
  if (!C) {
    while (FLY.k < FLY.slots.length && t > FLY.slots[FLY.k] + 2400) FLY.k++;
    var at = FLY.slots[FLY.k];
    if (at === undefined || t < at || DAY.closed) return;
    if (teamCallNow() || GAME.cur || DRILL.cur || RACE.cur || PLANE.cur || ITFIX.cur || HOOP.cur || TOSS.cur || BLK.cur || BUMP.cur || YAWN.cur) return;
    var free = PEOPLE.filter(function(q){ return !q.remote && !q.guest && q.state === "sit" && !q.trip && !(q.busyUntil > t) && visAt(q, t) && !q.chatWith && !q.visitor && !q.answering && (FLY_TEST || !lunchNow(q)) && !(rollAt(q, t) > 0) && !(q.act && (q.act.plan || q.act.n === "vcall")); });
    if (!free.length) return;
    FLY.k++;
    var V = free[Math.floor(R() * free.length)], N = null, nd = 4;
    free.forEach(function(q){ if (q === V) return; var d = Math.hypot(q.seat.x - V.seat.x, q.seat.z - V.seat.z); if (d < nd) { nd = d; N = q; } });
    var T0 = t + 1, sd = V.side, S = V.seat;
    C = FLY.cur = { v:V, n:N, t0:T0, end:T0 + 21, s1:T0 + 6.95, s2:T0 + 11.95, script:[] };
    C.H = new V3(S.x + sd * 0.3, 1.32, S.z + 0.05);
    C.E = new V3(S.x + sd * 2.6, 2.3, S.z - 2.2);
    C.X = new V3(S.x + sd * 3.2, 2.6, S.z + 2.6);
    C.D1 = new V3(S.x + sd * 0.42, 0.785, S.z - 0.08);
    C.D2 = new V3(S.x + sd * 0.4, 0.785, S.z + 0.12);
    C.pos = new V3().copy(C.E); C.target = { root:{ position:C.pos } };
    /* 3 Dec (Luis): at least a minute. The fly comes back twice (three rounds of 21 s with a short break) */
    C.round = 1;
    V.typeOn = false; V.decideAt = Math.max(V.decideAt || 0, T0 + 81); V.busyUntil = T0 + 81; NAPS[V.idx] = 0;
    /* the world steps in whole seconds, so the swat is set up a second early with its exact start time; otherwise it
       starts late and the slam is gone before anyone sees it */
    var swat = function(s){ return [s - 2.5, function(){ startAct(V, "swat", s - 1.5, 2.2); }]; };
    var look = function(a, d){ return [a, function(){ startAct(V, "turn", a, d, C.target); }]; };
    C.script = [look(T0 + 0.6, 5.5), swat(C.s1), look(C.s1 + 0.8, 3.5), swat(C.s2), look(C.s2 + 0.8, 6.9)];
    sayLater(V, choose(["Ugh, a fly.", "Where did you come from?", "Shoo! Go away!"]), T0 + 1.6, 2.6);
    sayLater(V, choose(["Missed!", "Nooo, so close.", "How?!"]), C.s1 + 0.5, 2.2);
    if (N) sayLater(N, choose(["Get it!", "It went that way!", "Lol good luck"]), C.s1 + 2.4, 2.2);
    sayLater(V, choose(["It's mocking me.", "Okay, you win.", "Fine. Stay."]), C.s2 + 0.6, 2.4);
    sayLater(V, choose(["And it's gone. Bye!", "Finally lol", "Back to work then."]), T0 + 18.2, 2.4);
    return;
  }
  while (C.script.length && C.script[0][0] <= t) C.script.shift()[1]();
  if (t > C.end) {
    if (C.round < 3) {
      var D = 30, V2 = C.v, N2 = C.n;
      C.round++; C.t0 += D; C.end += D; C.s1 += D; C.s2 += D;
      var swat2 = function(s){ return [s - 2.5, function(){ startAct(V2, "swat", s - 1.5, 2.2); }]; };
      var look2 = function(a, d){ return [a, function(){ startAct(V2, "turn", a, d, C.target); }]; };
      C.script = [look2(C.t0 + 0.6, 5.5), swat2(C.s1), look2(C.s1 + 0.8, 3.5), swat2(C.s2), look2(C.s2 + 0.8, 6.9)];
      if (C.round === 2) {
        sayLater(V2, choose(["Oh no. It's back.", "Nope. Not again.", "You've got to be kidding me."]), C.t0 + 1.6, 2.6);
        if (N2) sayLater(N2, choose(["It likes you lol", "It's your new pet now.", "Name it, it's family now."]), C.t0 + 4.4, 2.4);
        sayLater(V2, choose(["Missed AGAIN.", "How is it so fast?!", "This is personal now."]), C.s1 + 0.5, 2.2);
        if (N2) sayLater(N2, choose(["Use the stapler!", "Roll up a sell sheet!", "Try the other folder."]), C.s1 + 2.6, 2.2);
        sayLater(V2, choose(["Ugh. Gone again.", "Where did it go now?", "I need a bigger folder."]), C.t0 + 18.2, 2.4);
      } else {
        sayLater(V2, choose(["Round three. Let's go.", "It's back for revenge.", "Okay, this time for real."]), C.t0 + 1.6, 2.6);
        if (N2) sayLater(N2, choose(["I'm betting on the fly lol", "Fly 2, you 0.", "I'm filming this."]), C.t0 + 4.4, 2.4);
        sayLater(V2, choose(["So close!!", "It dodged me!", "Unbelievable."]), C.s1 + 0.5, 2.2);
        sayLater(V2, choose(["Okay, I give up. You win, fly.", "Fine, you can have the desk.", "I'm opening the window."]), C.s2 + 0.6, 2.4);
        if (N2) sayLater(N2, choose(["Best show of the day lol", "The fly wins the match.", "That fly deserves a desk."]), C.t0 + 18.4, 2.6);
      }
    } else FLY.cur = null;
  }
}
function flyDue(T, next){
  if (FLY.day !== dayKey()) return next;
  var C = FLY.cur;
  if (C) return Math.max(next, C.script.length ? C.script[0][0] : C.end + 0.001);
  var at = FLY.slots[FLY.k];
  return at === undefined ? Infinity : T < at ? at : next;
}
/* where the fly is: buzzing loops around the head, landing on the desk, darting off when the folder comes down */
var _fz = new V3(), _fp = new V3();
function flyBuzz(C, t, k, out){
  return out.set(C.H.x + k * (0.22 * Math.sin(6.3 * t) + 0.07 * Math.sin(19 * t)), C.H.y + k * (0.1 * Math.sin(4.7 * t) + 0.04 * Math.sin(23 * t)), C.H.z + k * (0.22 * Math.cos(5.3 * t) + 0.07 * Math.cos(17 * t)));
}
function flyPos(C, t, out){
  var u = t - C.t0, e;
  if (u < 2) { flyBuzz(C, t, u / 2, _fz); return out.lerpVectors(C.E, _fz, ease(u / 2)); }
  if (u < 5.2) return flyBuzz(C, t, 1, out);
  if (u < 5.6) { flyBuzz(C, t, 1, _fz); return out.lerpVectors(_fz, C.D1, ease((u - 5.2) / 0.4)); }
  if (u < 6.95) return out.copy(C.D1);
  if (u < 7.6) { flyBuzz(C, t, 1, _fz); _fz.y += 0.3 * (1 - (u - 6.95) / 0.65); return out.lerpVectors(C.D1, _fz, ease((u - 6.95) / 0.65)); }
  if (u < 10.2) return flyBuzz(C, t, 1, out);
  if (u < 10.6) { flyBuzz(C, t, 1, _fz); return out.lerpVectors(_fz, C.D2, ease((u - 10.2) / 0.4)); }
  if (u < 11.95) return out.copy(C.D2);
  if (u < 12.6) { flyBuzz(C, t, 1, _fz); _fz.y += 0.3 * (1 - (u - 11.95) / 0.65); return out.lerpVectors(C.D2, _fz, ease((u - 11.95) / 0.65)); }
  if (u < 16) return flyBuzz(C, t, 1.25, out);
  e = clamp((u - 16) / 3, 0, 1); flyBuzz(C, t, 1.25 * (1 - e), _fz);
  return out.lerpVectors(_fz, C.X, ease(e));
}
function flyDraw(t){
  if (!FLY_G) return;
  var C = FLY.cur, u = C ? t - C.t0 : -1;
  if (!C || u < 0 || u > 19) { FLY_G.visible = false; if (FLY_FOLDER) FLY_FOLDER.visible = false; return; }
  FLY_G.visible = C.v.root.visible;
  flyPos(C, t, C.pos); flyPos(C, t + 0.04, _fp);
  FLY_G.position.copy(C.pos);
  var still = (u >= 5.6 && u < 6.95) || (u >= 10.6 && u < 11.95);
  if (!still) { _fp.y = C.pos.y; if (_fp.distanceToSquared(C.pos) > 1e-8) FLY_G.lookAt(_fp); }
  FLY_G.userData.wings.forEach(function(w, i){ w.rotation.z = still ? (i ? -0.25 : 0.25) : (i ? -1 : 1) * 0.7 * Math.sin(t * 95); });
  /* the folder sits in the swatting hand */
  var V = C.v, a = V.act, b = V.rig && V.rig.b;
  if (FLY_FOLDER && b && a && a.n === "swat" && t - a.t0 > 0.15 && t - a.t0 < a.dur - 0.2) {
    b.RightHand.getWorldPosition(_fa); b.RightHandMiddle1.getWorldPosition(_fb);
    FLY_FOLDER.position.copy(_fa).lerp(_fb, 0.6);
    FLY_FOLDER.lookAt(_fb.sub(_fa).add(FLY_FOLDER.position));
    FLY_FOLDER.visible = V.root.visible;
  } else if (FLY_FOLDER) FLY_FOLDER.visible = false;
}
/* ---------- paper basketball: twice a workday someone spins the chair and shoots a crumpled paper ball at the bin
   across the aisle. First shot hits the rim and bounces out, second one goes in, the bin's owner comments. The ball's
   path is a pure function of the clock. ?hoop=1 runs one now (this screen only). */
var HOOP = { day:-1, slots:[], k:0, cur:null }, HOOP_LIVE = true, HOOP_TEST = /[?&]hoop=1/.test(location.search || ""), HOOP_B;
window.__hoop = function(){ var C = HOOP.cur; return { slots:HOOP.slots.map(function(x){ return fmtH(x / 3600); }), k:HOOP.k, a:C && C.a.id, b:C && C.b && C.b.id, u:C ? +(WT() - C.t0).toFixed(1) : null, bin:C && [C.P.x, C.P.y, C.P.z], balls:HOOP_B && HOOP_B.map(function(m){ return m.visible ? [m.position.x, m.position.y, m.position.z] : null; }) }; };
function hoopSlots(dk){
  if (HOOP.day === dk) return;
  HOOP.day = dk; HOOP.slots = []; HOOP.k = 0;
  var r = wrng("hoop", dk);
  /* late morning 10:45 to 11:45, mid afternoon 15:45 to 16:30 */
  if (HOOP_LIVE) [[9.6, 0.8], [10.75, 1], [13.2, 0.8], [14.3, 0.6], [15.75, 0.75]].forEach(function(w){ HOOP.slots.push((w[0] + r() * w[1]) * 3600); });
  if (HOOP_TEST) { var tz = torontoAt(WORLD_NOW()); HOOP.slots.unshift(tz.h * 3600 + tz.mi * 60 + tz.s + 15); }
}
function hoopTick(t, dk){
  hoopSlots(dk);
  var C = HOOP.cur;
  if (!C) {
    while (HOOP.k < HOOP.slots.length && t > HOOP.slots[HOOP.k] + 1800) HOOP.k++;
    var at = HOOP.slots[HOOP.k];
    if (at === undefined || t < at || DAY.closed) return;
    if (teamCallNow() || GAME.cur || DRILL.cur || RACE.cur || PLANE.cur || ITFIX.cur || FLY.cur || SELFIE.cur || TOSS.cur || BLK.cur || BUMP.cur || YAWN.cur) return;
    var free = PEOPLE.filter(function(q){ return !q.remote && !q.guest && q.state === "sit" && !q.trip && !(q.busyUntil > t) && visAt(q, t) && !q.chatWith && !q.visitor && !q.answering && (HOOP_TEST || !lunchNow(q)) && !(rollAt(q, t) > 0) && !(q.act && (q.act.plan || q.act.n === "vcall")); });
    var bin = BINS[0], shooters = free.filter(function(q){ var d = Math.hypot(q.seat.x - bin.pos.x, q.seat.z - bin.pos.z); return q.id !== "luis" && q.id !== "allyson" && d > 1.2 && d < 5; });
    if (!bin || !shooters.length) return;
    var A = shooters[Math.floor(R() * shooters.length)];
    /* who reacts: the bin's owner if they are at their desk, otherwise the closest person who is free */
    var B = bin.owner && free.indexOf(bin.owner) >= 0 ? bin.owner : null, nd = 5;
    if (!B) free.forEach(function(q){ if (q === A) return; var d = Math.hypot(q.seat.x - A.seat.x, q.seat.z - A.seat.z); if (d < nd) { nd = d; B = q; } });
    HOOP.k++;
    /* 3 Dec (Luis): at least a minute. 18 s of build up before the first shot, the two shots, then the talk after */
    var S0 = Math.ceil(t) + 2, T0 = S0 + 18, P = bin.pos, dir = new V3(P.x - A.seat.x, 0, P.z - A.seat.z).normalize(), sd = new V3(-dir.z, 0, dir.x);
    C = HOOP.cur = { a:A, b:B, t0:T0, end:T0 + 44, bin:{ root:{ position:new V3(P.x, 0.3, P.z) } } };
    C.S = new V3(A.seat.x + dir.x * 0.2, 1.45, A.seat.z + dir.z * 0.2);
    C.P = new V3(P.x, 0.37, P.z);
    C.Rim = new V3(P.x + dir.x * 0.12, 0.4, P.z + dir.z * 0.12);
    C.F = new V3(P.x - dir.x * 0.12 + sd.x * 0.38, 0.045, P.z - dir.z * 0.12 + sd.z * 0.38);
    C.F2 = new V3(C.F.x - dir.x * 0.22 + sd.x * 0.12, 0.045, C.F.z - dir.z * 0.22 + sd.z * 0.12);
    [A].concat(B ? [B] : []).forEach(function(q){ q.typeOn = false; q.decideAt = Math.max(q.decideAt || 0, T0 + 44); q.busyUntil = T0 + 44; NAPS[q.idx] = 0; });
    /* the world steps in whole seconds: each act is set up a second early with its exact start time */
    var shot = function(s){ return [s - 1, function(){ startAct(A, "hoop", s, 3.4, C.bin); A.act.casual = true; }]; };
    C.script = [shot(T0), shot(T0 + 6), [T0 + 9.5, function(){ startAct(A, "fist", T0 + 10, 2); }]];
    C.script.unshift([S0, function(){ startAct(A, "turn", S0, 16, C.bin); A.act.casual = true; }]);
    if (B) C.script.splice(1, 0, [S0 + 2, function(){ startAct(B, "turn", S0 + 2.5, 56, A); B.act.casual = true; }]);
    C.script.push([T0 + 13, function(){ startAct(A, "turn", T0 + 13, 30, B || C.bin); A.act.casual = true; }]);
    C.script.sort(function(x, y){ return x[0] - y[0]; });
    sayLater(A, choose(["Okay. Who thinks I can make it from here?", "Bet I can hit the bin from my desk.", "This paper is going in the bin. From here."]), S0 + 0.5, 3);
    if (B) sayLater(B, choose(["No way. That's too far.", "Ten bucks says you miss.", "Go on then, I'm watching."]), S0 + 4, 2.8);
    sayLater(A, choose(["Watch and learn.", "I used to play, you know.", "Easy. I do this every day."]), S0 + 7.4, 2.6);
    if (B) sayLater(B, choose(["Since when do you play basketball? lol", "Everyone says that.", "Sure you did."]), S0 + 10.6, 2.8);
    sayLater(A, choose(["Okay, focus. Wind check.", "Shh, I need silence.", "Let me stretch first lol"]), S0 + 13.8, 2.6);
    if (B) sayLater(B, choose(["Best two out of three?", "Rematch at lunch. Me against you.", "I'm putting a hoop on that bin."]), T0 + 14.5, 2.8);
    sayLater(A, choose(["Anytime. Bring your own paper.", "You're on. Loser gets coffee.", "Deal, but I'm the champion now."]), T0 + 18, 2.8);
    if (B) sayLater(B, choose(["And pick up your first shot, it's on the floor lol", "The first one is still on the floor, champ.", "Don't forget the brick on the floor."]), T0 + 22, 3);
    sayLater(A, choose(["That's for the cleaning crew lol", "Later. I'm enjoying my moment.", "Okay, okay, after this email."]), T0 + 26, 2.8);
    if (B) sayLater(B, choose(["Best entertainment all morning.", "I'm telling everyone you missed first.", "Highlight of my day, honestly."]), T0 + 30, 3);
    sayLater(A, choose(["Back to work. The legend rests.", "Retiring undefeated. Almost.", "Alright, back to real work."]), T0 + 34, 3);
    sayLater(A, choose(["Three-pointer. Watch this.", "And the crowd goes quiet...", "Nothing but net, here we go."]), T0 + 0.2, 2.4);
    sayLater(A, choose(["Rim! Nooo.", "Ugh, so close.", "That bin moved."]), T0 + 3.7, 2.2);
    if (B) sayLater(B, choose(["Brick! lol", "So close!", "Off the rim lol"]), T0 + 4.6, 2.4);
    sayLater(A, choose(["Swish!", "Nothing but net.", "And that's how it's done."]), T0 + 9.4, 2.4);
    if (B) sayLater(B, choose(["Okay, that one counts.", "Lucky shot lol", "Now pick up the first one."]), T0 + 11.4, 2.6);
    return;
  }
  while (C.script.length && C.script[0][0] <= t) C.script.shift()[1]();
  if (t > C.end) HOOP.cur = null;
}
function hoopDue(T, next){
  if (HOOP.day !== dayKey()) return next;
  var C = HOOP.cur;
  if (C) return Math.max(next, C.script.length ? C.script[0][0] : C.end + 0.001);
  var at = HOOP.slots[HOOP.k];
  return at === undefined ? Infinity : T < at ? at : next;
}
/* the ball: in the hand, in the air on an arc, off the rim, on the floor, or down in the bin */
function hoopArc(a, b, t0, t1, h, t, out){
  var u = clamp((t - t0) / (t1 - t0), 0, 1);
  out.lerpVectors(a, b, u); out.y += Math.sin(Math.PI * u) * h;
  return out;
}
var _hb = new V3();
function hoopDraw(t){
  if (!HOOP_B) return;
  var C = HOOP.cur, u = C ? t - C.t0 : -1, A = C && C.a, b = A && A.rig && A.rig.b;
  if (!C || u < 0) { HOOP_B[0].visible = HOOP_B[1].visible = false; return; }
  [0, 1].forEach(function(i){
    var m = HOOP_B[i], s0 = i ? 6 : 0, v = u - s0;
    if (v < 0.4) { m.visible = false; return; }
    m.visible = A.root.visible;
    if (v < 2.2) { if (b) { b.RightHand.getWorldPosition(m.position); b.RightHandMiddle1.getWorldPosition(_hb); m.position.lerp(_hb, 0.5); } return; }
    m.rotation.set(v * 7, v * 5, 0);
    if (i === 0) {
      if (v < 3.1) hoopArc(C.S, C.Rim, s0 + 2.2, s0 + 3.1, 0.9, u, m.position);
      else if (v < 3.6) hoopArc(C.Rim, C.F, s0 + 3.1, s0 + 3.6, 0.22, u, m.position);
      else { hoopArc(C.F, C.F2, s0 + 3.6, s0 + 4.4, 0, u, m.position); if (v > 4.4) m.rotation.set(4.4 * 7, 4.4 * 5, 0); }
    } else {
      if (v < 3.1) hoopArc(C.S, C.P, s0 + 2.2, s0 + 3.1, 0.9, u, m.position);
      else { m.position.set(C.P.x, lerp(0.37, 0.08, clamp((v - 3.1) / 0.25, 0, 1)), C.P.z); m.rotation.set(3.1 * 7, 3.1 * 5, 0); }
    }
  });
}
/* ---------- paper toss tournament: twice every workday (9 am to 1 pm and 3 to 4 pm) 2 or 3 people get up, stand on a line in the aisle about
   three metres from the office bin and take turns throwing crumpled paper, two shots each. The winner celebrates, the
   rest ask for a rematch, then they go back to their desks. ?toss=1 runs one now (this screen only). */
var TOSS = { day:-1, slots:[], k:0, cur:null }, TOSS_LIVE = true, TOSS_TEST = /[?&]toss=1/.test(location.search || ""), TOSS_B, TOSS_GAP = 4.5;
window.__toss = function(){ var C = TOSS.cur; return { slots:TOSS.slots.map(function(x){ return fmtH(x / 3600); }), k:TOSS.k, ph:C && C.ph, team:C ? C.team.map(function(q){ return q.id + ":" + q.state; }) : [], u:C && C.T ? +(WT() - C.T).toFixed(1) : null, shots:C && C.shots ? C.shots.map(function(s){ return s.q.id + (s.in ? "+" : "-"); }) : null, bin:[BINS[0].pos.x, 0.3, BINS[0].pos.z], balls:TOSS_B && TOSS_B.map(function(m){ return m.visible ? [m.position.x, m.position.y, m.position.z] : null; }) }; };
function tossSlots(dk){
  if (TOSS.day === dk) return;
  TOSS.day = dk; TOSS.slots = []; TOSS.k = 0;
  var r = wrng("toss", dk);
  /* twice every workday, at a different time each day: once between 9 am and 1 pm, once between 3 and 4 pm */
  if (TOSS_LIVE) [[9, 1.6], [11, 1.6], [13.4, 0.9], [14.4, 0.5], [15, 0.92], [16.05, 0.4]].forEach(function(w){ TOSS.slots.push((w[0] + r() * w[1]) * 3600); });
  if (TOSS_TEST) { var tz = torontoAt(WORLD_NOW()); TOSS.slots.unshift(tz.h * 3600 + tz.mi * 60 + tz.s + 15); }
}
function tossEnd(C, t){
  C.team.forEach(function(q, i){ if (q.trip && q.trip.kind === "spot") { if (q.state === "stay") setState(q, "stay", t, 0.4 + i * 1.1); else q.trip.stay = 0.1; } });
  TOSS.cur = null;
}
function tossTick(t, dk){
  tossSlots(dk);
  var C = TOSS.cur;
  if (!C) {
    while (TOSS.k < TOSS.slots.length && t > TOSS.slots[TOSS.k] + 1800) TOSS.k++;
    var at = TOSS.slots[TOSS.k];
    if (at === undefined || t < at || DAY.closed) return;
    if (teamCallNow() || GAME.cur || DRILL.cur || RACE.cur || PLANE.cur || ITFIX.cur || FLY.cur || SELFIE.cur || HOOP.cur || (CARRY.cur && CARRY.cur.ph !== "wait") || BLK.cur || BUMP.cur || YAWN.cur) return;
    var free = shuffle(PEOPLE.filter(function(q){ return !q.remote && !q.guest && q.state === "sit" && !q.trip && !(q.busyUntil > t) && visAt(q, t) && !q.chatWith && !q.visitor && !q.answering && (TOSS_TEST || !lunchNow(q)) && !(rollAt(q, t) > 0) && !(q.act && (q.act.plan || q.act.n === "vcall")); }));
    var askers = free.filter(function(q){ return q.id !== "luis" && q.id !== "allyson"; });
    if (free.length < 2 || !askers.length) return;
    TOSS.k++;
    var A = askers[0], n = Math.min(free.length, R() < 0.5 ? 3 : 2);
    var team = [A].concat(free.filter(function(q){ return q !== A; }).sort(function(x, y){ return Math.hypot(x.seat.x - A.seat.x, x.seat.z - A.seat.z) - Math.hypot(y.seat.x - A.seat.x, y.seat.z - A.seat.z); }).slice(0, n - 1));
    /* the throwing line: across the aisle, about three metres in front of the bin */
    var P = BINS[0].pos, lz = P.z + 2.9, xs = team.length === 3 ? [-0.75, 0, 0.75] : [-0.45, 0.45];
    C = TOSS.cur = { ph:"gather", t0:t, team:team, bin:{ root:{ position:new V3(P.x, 0.3, P.z) } } };
    team.forEach(function(q, i){
      var sp = new V3(xs[i], 0, lz);
      q.act = null; q.typeOn = false; q.decideAt = t + 300; q.tossSpot = sp;
      goSpot(q, t + 0.5 + i * 1.1, sp, new V3(P.x, 0, P.z), 300, "Paper toss tournament", null, null, null);
    });
    sayLater(A, choose(["Paper toss, best of two. Who's in?", "Tournament time. Loser buys coffee.", "Okay, paper toss challenge. Now."]), t + 0.4, 3);
    sayLater(team[1], choose(["Oh, you're going down.", "I'm in!", "Say no more."]), t + 3.4, 2.6);
    if (team[2]) sayLater(team[2], choose(["Count me in.", "Wait for me!", "I never miss lol"]), t + 5.6, 2.4);
    return;
  }
  if (C.ph === "gather") {
    var there = C.team.every(function(q){ return q.state === "stay"; });
    if (!there && t - C.t0 < 90) return;
    if (!there) { tossEnd(C, t); return; }
    /* who makes what: one winner sinks both, everyone else sinks at most one, so there is never a tie */
    /* 3 Dec (Luis): at least a minute. 10 s of trash talk before the first shot and a longer wrap-up */
    var n = C.team.length, w = Math.floor(R() * n), T = Math.ceil(t) + 10, P = BINS[0].pos;
    C.ph = "play"; C.T = T; C.w = C.team[w]; C.shots = [];
    sayLater(C.team[0], choose(["Okay, rules: two shots each, from this line.", "Two shots each. No stepping over the line.", "Line is right here. Two each."]), T - 9, 2.8);
    sayLater(C.team[1], choose(["I've been practicing all week.", "Prepare to lose lol", "Can I get a warm-up shot?"]), T - 6, 2.6);
    sayLater(C.team[n - 1 > 1 ? 2 : 0], choose(["No warm-ups! Let's go.", "Loser buys coffee, right?", "Winner gets the golden bin lol"]), T - 3, 2.6);
    var made = C.team.map(function(q, i){ return i === w ? [true, true] : R() < 0.5 ? [false, false] : (R() < 0.5 ? [true, false] : [false, true]); });
    C.script = [];
    [0, 1].forEach(function(r){ C.team.forEach(function(q, i){
      var j = C.shots.length, s = T + j * TOSS_GAP, sp = q.tossSpot, dir = new V3(P.x - sp.x, 0, P.z - sp.z).normalize(), sd = new V3(-dir.z, 0, dir.x), side = j % 2 ? 1 : -1;
      var S = { q:q, s:s, in:made[i][r] };
      S.S = new V3(sp.x + dir.x * 0.3, 1.62, sp.z + dir.z * 0.3);
      S.P = new V3(P.x, 0.37, P.z);
      S.Rim = new V3(P.x - dir.x * 0.12, 0.4, P.z - dir.z * 0.12);
      S.F = new V3(P.x - dir.x * 0.3 + sd.x * side * 0.32, 0.045, P.z - dir.z * 0.3 + sd.z * side * 0.32);
      S.F2 = new V3(S.F.x - dir.x * 0.18 + sd.x * side * 0.14, 0.045, S.F.z - dir.z * 0.18 + sd.z * side * 0.14);
      C.shots.push(S);
      /* the world steps in whole seconds: each act is set up a second early with its exact start time */
      C.script.push([s - 1, function(){ startAct(q, "hoop", s, 3.4, C.bin); }]);
      sayLater(q, S.in ? choose(["Swish!", "Nothing but net.", "Too easy.", "Yes!"]) : choose(["Nooo.", "Off the rim!", "Ugh.", "That bin moved."]), s + 3.3, 1.9);
    }); });
    var E = T + C.shots.length * TOSS_GAP;
    C.script.push([E - 0.5, function(){ startAct(C.w, "fist", E, 2); }]);
    C.script.sort(function(a, b){ return a[0] - b[0]; });
    var losers = C.team.filter(function(q){ return q !== C.w; });
    sayLater(C.w, choose(["Champion! Coffee's on you.", "Undefeated. Write it down.", "And that's the tournament."]), E + 0.2, 2.8);
    sayLater(losers[0], choose(["Rematch tomorrow.", "The light was in my eyes.", "Best of five?"]), E + 3.2, 2.6);
    sayLater(C.w, choose(["Nope. The record stands.", "Tomorrow, same line. Bring your A game.", "Anytime, anywhere."]), E + 6.6, 2.6);
    sayLater(losers[losers.length - 1], choose(["Did anyone film that? I want a review.", "I demand an instant replay.", "That last shot was a foul lol"]), E + 10, 2.8);
    sayLater(C.w, choose(["Okay, someone pick up the paper lol", "Who's cleaning up the misses?", "Paper on the floor goes to the losers."]), E + 13.6, 2.6);
    sayLater(losers[0], choose(["Fine. Back to work, champ.", "Okay okay. Desks, everyone.", "Alright, emails are calling."]), E + 17, 2.6);
    C.end = E + 21;
    C.team.forEach(function(q){ q.smileUntil = E + 21; });
    return;
  }
  if (C.ph === "play") {
    while (C.script.length && C.script[0][0] <= t) C.script.shift()[1]();
    if (t >= C.end) tossEnd(C, t);
  }
}
function tossDue(T, next){
  if (TOSS.day !== dayKey()) return next;
  var C = TOSS.cur;
  if (C) return C.ph === "play" ? Math.max(next, C.script.length ? C.script[0][0] : C.end + 0.001) : next;
  var at = TOSS.slots[TOSS.k];
  return at === undefined ? Infinity : T < at ? at : next;
}
var _tb = new V3();
function tossDraw(t){
  if (!TOSS_B) return;
  var C = TOSS.cur;
  TOSS_B.forEach(function(m, j){
    var S = C && C.shots && C.shots[j], v = S ? t - S.s : -1, b = S && S.q.rig && S.q.rig.b;
    if (!S || v < 0.4) { m.visible = false; return; }
    /* each player's paper is the colour of their name dot, so you can tell whose ball is whose */
    if (m.userData.who !== S.q.id) { m.userData.who = S.q.id; m.material.color.set(S.q.shirt || "#f4f2ec"); }
    m.visible = true;
    if (v < 2.2) { if (b) { b.RightHand.getWorldPosition(m.position); b.RightHandMiddle1.getWorldPosition(_tb); m.position.lerp(_tb, 0.5); } else m.visible = false; return; }
    m.rotation.set(v * 7, v * 5, 0);
    if (S.in) {
      if (v < 3.1) hoopArc(S.S, S.P, S.s + 2.2, S.s + 3.1, 0.75, t, m.position);
      else { m.position.set(S.P.x, lerp(0.37, 0.08, clamp((v - 3.1) / 0.25, 0, 1)), S.P.z); m.rotation.set(3.1 * 7, 3.1 * 5, 0); }
    } else {
      if (v < 3.1) hoopArc(S.S, S.Rim, S.s + 2.2, S.s + 3.1, 0.75, t, m.position);
      else if (v < 3.6) hoopArc(S.Rim, S.F, S.s + 3.1, S.s + 3.6, 0.22, t, m.position);
      else { hoopArc(S.F, S.F2, S.s + 3.6, S.s + 4.4, 0, t, m.position); if (v > 4.4) m.rotation.set(4.4 * 7, 4.4 * 5, 0); }
    }
  });
}
/* ---------- five daily moments (Dec 2): power cut, decorating the tree, a call on the move, a fist bump and a
   contagious yawn. Each one picks its times of day from the date (between 8 am and 4 pm), so every screen sees the
   same thing at the same moment. Test flags run one 15 s after the page loads (this screen only):
   ?blackout=1  ?tree=1  ?phonewalk=1  ?bump=1  ?yawn=1 */
function evSlots(E, name, dk, n, test){
  if (E.day === dk) return;
  E.day = dk; E.slots = []; E.k = 0;
  var r = wrng(name, dk), w = 8 / n;
  for (var i = 0; i < n; i++) E.slots.push((8 + i * w + r() * w * 0.85) * 3600);
  if (test) { var tz = torontoAt(WORLD_NOW()); E.slots.unshift(tz.h * 3600 + tz.mi * 60 + tz.s + 15); }
}
function evNext(E, t, test){
  while (E.k < E.slots.length && t > E.slots[E.k] + 2400) E.k++;
  var at = E.slots[E.k];
  return !(at === undefined || t < at || (DAY.closed && !test));
}
function evRun(E, t){
  var C = E.cur;
  while (C.script.length && C.script[0][0] <= t) C.script.shift()[1]();
  if (t > C.end) E.cur = null;
}
function evDue(E, T, next){
  if (E.day !== dayKey()) return next;
  var C = E.cur;
  if (C) return Math.max(next, C.script.length ? C.script[0][0] : C.end + 0.001);
  var at = E.slots[E.k];
  return at === undefined ? Infinity : T < at ? at : next;
}
function evShuffle(a){ for (var i = a.length - 1; i > 0; i--) { var j = Math.floor(R() * (i + 1)), x = a[i]; a[i] = a[j]; a[j] = x; } return a; }
function evSort(C){ C.script.sort(function(a, b){ return a[0] - b[0]; }); }
/* the office-wide moments that must not overlap with these */
function evBusy(){
  return teamCallNow() || GAME.cur || DRILL.cur || RACE.cur || SELFIE.cur || TOSS.cur || (CARRY.cur && CARRY.cur.ph !== "wait") ||
    BLK.cur || TREE.cur || PCALL.cur || BUMP.cur || YAWN.cur;
}
function evFree(t, test){
  return PEOPLE.filter(function(q){ return !q.remote && !q.guest && q.state === "sit" && !q.trip && !(q.busyUntil > t) && visAt(q, t) && !q.chatWith && !q.visitor && !q.answering && (test || !lunchNow(q)) && !(rollAt(q, t) > 0) && !(q.act && (q.act.plan || q.act.n === "vcall")); });
}
function evHold(q, until){ q.typeOn = false; q.busyUntil = Math.max(q.busyUntil || 0, until); q.decideAt = Math.max(q.decideAt || 0, until + 1); NAPS[q.idx] = 0; }
function evNear(q, list, max){
  return list.filter(function(o){ return o !== q; }).map(function(o){ return [o, Math.hypot(o.seat.x - q.seat.x, o.seat.z - q.seat.z)]; })
    .filter(function(x){ return x[1] < max; }).sort(function(a, b){ return a[1] - b[1]; }).map(function(x){ return x[0]; });
}

/* 1. power cut: once a workday the lights, the screens and the Christmas lights go out for about ten seconds. Everyone
   stops, looks up and around, says something, and then it all flickers back on by itself. */
var BLK = { day:-1, slots:[], k:0, cur:null }, BLK_TEST = /[?&]blackout=1/.test(location.search || "");
window.__blk = function(){ var C = BLK.cur; return { slots:BLK.slots.map(function(x){ return fmtH(x / 3600); }), k:BLK.k, u:C ? +(WT() - C.t0).toFixed(1) : null, lvl:blkLvl(WT()) }; };
function blkTick(t, dk){
  evSlots(BLK, "blackout", dk, 1, BLK_TEST);
  if (BLK.cur) return evRun(BLK, t);
  if (!evNext(BLK, t, BLK_TEST) || evBusy() || FLY.cur || HOOP.cur || PLANE.cur || ITFIX.cur) return;
  var inn = PEOPLE.filter(function(q){ return !q.remote && !q.guest && q.state === "sit" && visAt(q, t) && !q.chatWith && !q.visitor; });
  if (inn.length < 2) return;
  BLK.k++;
  /* 3 Dec (Luis): at least a minute. 50 s dark, then a short talk once the lights are back */
  var T0 = Math.ceil(t) + 1, ON = T0 + 50, C = BLK.cur = { t0:T0, on:ON, end:ON + 14, script:[] };
  /* who talks: shuffled with the world dice, at most four voices while it is dark, two when it comes back */
  var who = evShuffle(inn.slice());
  inn.forEach(function(q, i){
    evHold(q, C.end);
    C.script.push([T0 + 0.3 + (i % 4) * 0.25, function(){ startAct(q, "gazeup", WT(), 2.6 + R() * 1.4); }]);
    var nb = evNear(q, inn, 3.2)[0];
    if (nb) C.script.push([T0 + 3.6 + (i % 3) * 0.4, function(){ startAct(q, "turn", WT(), 4.6, nb); q.act.casual = true; }]);
    /* a long one: half of them check their phones, then everyone chats with the neighbour while they wait */
    if (i % 2 === 0) C.script.push([T0 + 10 + (i % 3) * 0.6, function(){ if (q.state === "sit") startAct(q, "phone", WT(), 10); }]);
    else C.script.push([T0 + 12 + (i % 3) * 0.5, function(){ if (q.state === "sit") startAct(q, "gazeup", WT(), 3.5); }]);
    if (nb) C.script.push([T0 + 21.5 + (i % 3) * 0.4, function(){ if (q.state === "sit") { startAct(q, "turn", WT(), 7, nb); q.act.casual = true; } }]);
    if (i % 2 === 1) C.script.push([T0 + 30 + (i % 3) * 0.6, function(){ if (q.state === "sit") startAct(q, "phone", WT(), 9); }]);
    if (nb) C.script.push([T0 + 40 + (i % 3) * 0.4, function(){ if (q.state === "sit") { startAct(q, "turn", WT(), 8, nb); q.act.casual = true; } }]);
  });
  var L4 = [["Facilities says ten minutes. Maybe.", "The whole street is out, apparently.", "My phone says the hydro is down in the area."],
            ["So... anyone want to play cards?", "Story time while we wait?", "Okay, who has snacks?"],
            ["The fridge better stay cold lol", "My lunch is in that fridge!", "Somebody save the milk."],
            ["Honestly, best meeting of the week.", "This is the quietest the office has ever been.", "I can hear myself think for once lol"]];
  who.slice(0, 4).forEach(function(q, i){ sayLater(q, choose(L4[i]), T0 + 29 + i * 4.6, 2.8); });
  sayLater(who[0], choose(["Wait, I think I heard something...", "Is that the fridge? I hear something.", "Oh, something just clicked."]), ON - 3.5, 2.4);
  var L2 = [["Anyone have a flashlight?", "Should we call facilities?", "Phone at 12%, perfect timing lol"],
            ["Still nothing...", "It's so quiet without the computers.", "I guess this is my break now lol"],
            ["How long is this going to take?", "My coffee is getting cold.", "At least the windows still work lol"],
            ["Maybe it's the whole street.", "If it's out at 4, I'm going home lol", "Okay this is kind of nice actually."]];
  who.slice(0, 4).forEach(function(q, i){ sayLater(q, choose(L2[i]), T0 + 11 + i * 4.5, 2.6); });
  /* two or three get up and meet in the aisle to talk about it, and go back to their desks when the lights return */
  var up = who.slice(4, 7).filter(function(q){ return !q.trip; });
  if (up.length < 2) up = who.slice(Math.max(0, who.length - 3)).filter(function(q){ return !q.trip; });
  var ZC = 1.4, SP = [new V3(-0.22, 0, ZC - 0.3), new V3(0.24, 0, ZC + 0.25), new V3(-0.15, 0, ZC + 0.75)];
  var L3 = [["Is it the whole floor?", "Let's see if the hallway has power.", "Okay, who plugged in a heater? lol"],
            ["I think it's the whole building.", "Facilities is on it, I hope.", "Not me! I swear lol"],
            ["Good excuse for a break.", "This never happens!", "I was about to hit send..."]];
  up.slice(0, 3).forEach(function(q, i){
    var start = T0 + 7 + i * 1.3, mid = new V3(SP.reduce(function(a, v){ return a + v.x; }, 0) / 3, 1.5, ZC + 0.25);
    C.script.push([start, function(){
      if (q.state !== "sit" || q.trip) return;
      goSpot(q, WT(), SP[i], mid, Math.max(6, ON + 1.2 - WT() - 6), "Talking about the power cut", "talk", function(p2, ta){
        sayLater(p2, choose(L3[i]), ta + 1 + i * 2.6, 2.6);
      });
    }]);
  });
  var L1 = [["Uh oh.", "Whoa, lights!", "Did the power just go out?"],
            ["Noooo my file!", "I didn't save. I didn't save!!", "Was that just us?"],
            ["Is it the whole building?", "Everyone okay over there? lol", "Can't see a thing."],
            ["My screen just went black.", "Well, coffee break then?", "Someone check the breaker!"]];
  who.slice(0, 4).forEach(function(q, i){ sayLater(q, choose(L1[i]), T0 + 0.8 + i * 1.9, 2.3); });
  var face = who[1] || who[0];
  C.script.push([T0 + 2.7, function(){ if (face.state === "sit") startAct(face, "facepalm", WT(), 2.4); }]);
  sayLater(who[0], choose(["And we're back!", "There it is!", "Phew!", "Lights!! Yay!"]), ON + 1.0, 2.4);
  if (who[2] || who[1]) sayLater(who[2] || who[1], choose(["Please tell me it autosaved...", "Okay, back to work lol", "That was weird.", "Ha, that woke me up."]), ON + 2.8, 2.6);
  C.script.push([ON + 1.0, function(){ if (who[0].state === "sit") startAct(who[0], "fist", WT(), 1.6); }]);
  if (who[3]) sayLater(who[3], choose(["Everyone save your work now!", "Ctrl S, everybody. Ctrl S!", "Restarting everything, give me a minute."]), ON + 5.6, 2.6);
  if (who[1]) sayLater(who[1], choose(["Best break of the day lol", "That was kind of fun, not gonna lie.", "Let's never do that again."]), ON + 9, 2.6);
  evSort(C);
}
/* how far the office lights are cut right now: a short flicker as it dies, dark, then a flicker back on */
function blkLvl(t){
  var C = BLK.cur; if (!C) return 0;
  var u = t - C.t0, v = t - C.on;
  if (u < 0) return 0;
  if (u < 0.12) return 1;
  if (u < 0.24) return 0.3;
  if (v < 0) return 1;
  if (v < 0.7) return Math.floor(v * 9) % 2 ? 0.15 : 1;
  return 0;
}

/* 2. decorating the big tree by the entrance: every workday at 11 am, from Dec 2 to the end of December, one person
   picked at random walks over and hangs one ornament (a bell, a candy cane, a gift, a snowflake, a gingerbread man,
   a little star or an icicle: clearly different from the coloured light bulbs), so the tree fills up one ornament a
   day. On the last workday before Christmas the same person also puts the star on top. ?tree=1 runs one now. */
var TREE = { day:-1, slots:[], k:0, cur:null, hung:[] }, TREE_TEST = /[?&]tree=1/.test(location.search || ""), TREE_O, TREE_HAND, TREE_HAND_I = -1;
window.__tree = function(){ var C = TREE.cur; return { slots:TREE.slots.map(function(x){ return fmtH(x / 3600); }), k:TREE.k, base:treeBase(), hung:TREE.hung.length, total:treeTotal(), star:treeStarDay(), who:C && C.p && C.p.id, u:C ? +(WT() - C.t0).toFixed(1) : null }; };
function treeWorkday(d){ var w = d.getDay(); if (w === 0 || w === 6) return false; var k = d.getFullYear() + "-" + String(d.getMonth() + 1).padStart(2, "0") + "-" + String(d.getDate()).padStart(2, "0"); return !HOLIDAYS[k]; }
/* workdays in December from the 2nd, before day "upto" (exclusive): one ornament each */
function treeDays(y, upto){ var n = 0; for (var k = 2; k < upto && k <= 31; k++) if (treeWorkday(new Date(y, 11, k))) n++; return n; }
function treeTotal(){ var d = DAY.d || worldDate(), y = d.getMonth() === 0 ? d.getFullYear() - 1 : d.getFullYear(); return treeDays(y, 32); }
/* ?treedays=N shows the tree as it will look N workdays from now (this screen only) */
var TREE_EXTRA = +((/[?&]treedays=(\d+)/.exec(location.search || "") || [])[1] || 0);
function treeBase(){
  if (TREE_EXTRA) return Math.min(treeTotal() - 1, TREE_EXTRA);
  var d = DAY.d || worldDate(), m = d.getMonth();
  if (m === 0) return treeTotal();
  if (m !== 11) return 0;
  return treeDays(d.getFullYear(), d.getDate());
}
function treeLastDay(y){ for (var d = 23; d > 15; d--) if (treeWorkday(new Date(y, 11, d))) return d; return 23; }
/* 0 no star, 1 today is the star day, 2 the star is already up */
function treeStarDay(){
  var d = DAY.d || worldDate(), m = d.getMonth(), last = treeLastDay(d.getFullYear());
  if (m === 0) return 2;
  if (m !== 11) return 0;
  return d.getDate() > last ? 2 : d.getDate() === last ? 1 : 0;
}
function treeTick(t, dk){
  if (SEASON !== "christmas" || !seasonFx.tree2) return;
  var d = DAY.d || worldDate();
  if (TREE.day !== dk) {
    TREE.day = dk; TREE.hung = []; TREE.starAt = 0; TREE.k = 0; TREE.slots = [10 * 3600];
    if (TREE_TEST) { var tz = torontoAt(WORLD_NOW()); TREE.slots.unshift(tz.h * 3600 + tz.mi * 60 + tz.s + 15); }
  }
  if (TREE.cur) return evRun(TREE, t);
  if (!TREE_TEST && (d.getMonth() !== 11 || d.getDate() < 2)) { TREE.k = TREE.slots.length; return; }
  if (!evNext(TREE, t, TREE_TEST) || evBusy()) return;
  var free = evFree(t, true);
  if (!free.length) return;
  TREE.k++;
  var p = free[Math.floor(R() * free.length)], star = treeStarDay() === 1 && !TREE_TEST, T0 = Math.ceil(t) + 1;
  var C = TREE.cur = { p:p, t0:T0, end:T0 + 110, star:star, script:[] };
  evHold(p, T0 + 75);
  sayLater(p, choose(["10 o'clock, ornament time!", "My turn for the tree today!", "Okay, today's ornament..."]), T0, 2.4);
  C.script.push([T0 + 1.2, function(){
    var tr = goSpot(p, WT(), new V3(0.62, 0, 5.12), new V3(1.25, 1.1, 5.75), star ? 46 : 40, star ? "Putting the star on the tree" : "Decorating the tree", "reach", function(q, ta){
      var hang = ta + 3.2;
      /* 3 Dec (Luis): at least a minute. They step back, fix it twice, and the room weighs in */
      C.end = ta + 52;
      var sh = star ? 12 : 0;
      C.script.push([ta + 12 + sh, function(){ if (q.trip) startAct(q, "reach", WT(), 3.2); }]);
      C.script.push([ta + 24 + sh, function(){ if (q.trip) startAct(q, "reach", WT(), 3.2); }]);
      sayLater(q, choose(["Hmm. Is it straight?", "Wait, it's crooked.", "Does this look even to you?"]), ta + 8 + sh, 2.6);
      sayLater(q, choose(["A little to the left...", "Let me move it up a bit.", "Okay, one more try."]), ta + 11.6 + sh, 2.4);
      sayLater(q, choose(["Better? Be honest.", "How about now?", "Tell me that's better."]), ta + 16.5 + sh, 2.4);
      sayLater(q, choose(["Okay, no. Back where it was lol", "Nope, the first spot was better.", "You know what, back it goes."]), ta + 23.4 + sh, 2.6);
      sayLater(q, choose(["Done! The tree is getting full.", "Perfect. Tomorrow someone else's turn.", "Okay, I'm happy with that."]), ta + 30 + sh, 2.6);
      sayLater(q, choose(["How many more days until Christmas?", "Who's next tomorrow?", "We need more lights on the left side."]), ta + 35 + sh, 2.6);
      C.script.push([hang, function(){ TREE.hung.push(hang); }]);
      sayLater(q, choose(["One more for the tree!", "Right... here.", "Perfect spot.", "Looking good!"]), ta + 0.6, 2.4);
      if (star) {
        C.script.push([ta + 5.5, function(){ q.trip.star = true; q.trip.face = new V3(1.25, 1.6, 5.75); startAct(q, "reach", WT(), 5); }]);
        C.script.push([ta + 8.6, function(){ TREE.starAt = WT(); }]);
        sayLater(q, choose(["And the star goes on top!", "Okay, the big moment... the star!"]), ta + 5.8, 2.4);
      }
      var others = PEOPLE.filter(function(o){ return o !== q && !o.remote && !o.guest && o.state === "sit" && visAt(o, ta); });
      if (others.length) sayLater(others[Math.floor(R() * others.length)], star ? choose(["Yesss! Now it's Christmas!", "Perfect!!", "The star! Finally!"]) : choose(["Love that one!", "Ooh, nice one.", "Getting fuller every day!", "Cute!!"]), ta + (star ? 9.4 : 4.6), 2.4);
      if (others.length > 1) {
        var o1 = others[(Math.floor(R() * others.length) + 1) % others.length], o2 = others[Math.floor(R() * others.length)];
        sayLater(o1, choose(["Looks straight from here!", "Little to the right lol", "It's perfect, stop touching it!"]), ta + 14 + sh, 2.4);
        sayLater(o2, choose(["Leave it, it's perfect.", "Now it's crooked lol", "Honestly the first spot was best."]), ta + 20 + sh, 2.4);
        sayLater(o1, choose(["The tree looks amazing this year.", "Best tree we've ever had.", "We need a group photo with it."]), ta + 33 + sh, 2.6);
        sayLater(o2, choose(["Agreed. Group photo on Friday!", "I'm bringing an ornament tomorrow.", "I call dibs on tomorrow!"]), ta + 38.4 + sh, 2.6);
      }
      evSort(C);
    });
    tr.tree = true;
  }]);
}
function treeDue(T, next){ return evDue(TREE, T, next); }
/* one ornament: seven kinds that look nothing like the light bulbs, in a few colours each */
function treeOrn(i){
  var g = new T.Group(), kind = i % 7, pal = [["#c8202f", "#ffd36b"], ["#2a7de1", "#f2efe8"], ["#d4a017", "#c8202f"], ["#1f9d55", "#f2efe8"]][Math.floor(i / 7) % 4];
  var mt = function(c, o){ return M(c, Object.assign({ roughness:0.35, metalness:0.25 }, o || {})); };
  if (kind === 0) {           /* bell */
    var bl = new T.Mesh(new T.ConeGeometry(0.034, 0.055, 14, 1, true), mt("#e0b23a", { metalness:0.6, roughness:0.25, side:T.DoubleSide })); bl.position.y = -0.02; g.add(bl);
    add(G.lowSph, mt("#e0b23a", { metalness:0.6 }), 0.012, 0.012, 0.012, 0, 0.012, 0, g, false);
    add(G.lowSph, mt("#7a5a1a"), 0.01, 0.01, 0.01, 0, -0.05, 0, g, false);
    add(G.box, mt("#c8202f"), 0.04, 0.012, 0.012, 0, 0.022, 0, g, false);
  } else if (kind === 1) {    /* candy cane */
    for (var s = 0; s < 5; s++) add(G.cyl, mt(s % 2 ? "#f2efe8" : "#c8202f"), 0.016, 0.014, 0.016, 0, -0.05 + s * 0.014, 0, g, false);
    var hook = new T.Mesh(new T.TorusGeometry(0.016, 0.008, 6, 12, Math.PI), mt("#c8202f")); hook.position.set(0.016, 0.02, 0); g.add(hook);
  } else if (kind === 2) {    /* gift box */
    add(G.box, mt(pal[0], { metalness:0.1 }), 0.05, 0.045, 0.05, 0, -0.02, 0, g, false);
    add(G.box, mt(pal[1], { metalness:0.1 }), 0.052, 0.047, 0.012, 0, -0.02, 0, g, false);
    add(G.box, mt(pal[1], { metalness:0.1 }), 0.012, 0.047, 0.052, 0, -0.02, 0, g, false);
    add(G.lowSph, mt(pal[1]), 0.014, 0.01, 0.014, 0, 0.006, 0, g, false);
  } else if (kind === 3) {    /* snowflake */
    var sw = new T.MeshBasicMaterial({ color:0xf4fbff, toneMapped:false });
    for (var a = 0; a < 3; a++) { var arm = add(G.box, sw, 0.08, 0.008, 0.006, 0, -0.01, 0, g, false); arm.rotation.z = a * Math.PI / 3; }
    add(G.lowSph, sw, 0.012, 0.012, 0.008, 0, -0.01, 0, g, false);
  } else if (kind === 4) {    /* gingerbread man */
    var gb = mt("#a0612b", { metalness:0 }), ic = mt("#f7f3ea", { metalness:0 });
    add(G.lowSph, gb, 0.018, 0.018, 0.01, 0, 0.012, 0, g, false);
    add(G.box, gb, 0.026, 0.032, 0.012, 0, -0.016, 0, g, false);
    add(G.box, gb, 0.052, 0.01, 0.01, 0, -0.008, 0, g, false);
    add(G.box, gb, 0.01, 0.026, 0.01, -0.008, -0.04, 0, g, false).rotation.z = 0.25;
    add(G.box, gb, 0.01, 0.026, 0.01, 0.008, -0.04, 0, g, false).rotation.z = -0.25;
    add(G.box, ic, 0.004, 0.004, 0.004, 0, -0.008, 0.007, g, false); add(G.box, ic, 0.004, 0.004, 0.004, 0, -0.02, 0.007, g, false);
  } else if (kind === 5) {    /* little star */
    var sh = new T.Shape();
    for (var k = 0; k < 10; k++) { var ra = k % 2 ? 0.016 : 0.038, an = Math.PI / 2 + k * Math.PI / 5; if (k) sh.lineTo(Math.cos(an) * ra, Math.sin(an) * ra); else sh.moveTo(Math.cos(an) * ra, Math.sin(an) * ra); }
    var st = new T.Mesh(new T.ExtrudeGeometry(sh, { depth:0.01, bevelEnabled:false }), mt(i % 2 ? "#cfd6df" : "#ff8fb1", { metalness:0.55, roughness:0.2 })); st.position.set(0, -0.012, -0.005); g.add(st);
  } else {                    /* icicle */
    var ici = new T.Mesh(new T.ConeGeometry(0.016, 0.09, 8), new T.MeshStandardMaterial({ color:"#bfe6ff", roughness:0.1, metalness:0.2, transparent:true, opacity:0.85 })); ici.rotation.x = Math.PI; ici.position.y = -0.035; g.add(ici);
  }
  g.traverse(function(o){ o.userData.dyn = true; });
  return g;
}
/* the ornaments live on the big tree from the start (hidden) and show up one a day, spread around the tree */
function treeBuild(){
  var tg = seasonFx.tree2; if (!tg || TREE_O) return;
  TREE_O = [];
  var N = Math.max(1, treeTotal()), r = seeded(77);
  for (var i = 0; i < N; i++) {
    /* each day lands somewhere new: alternate low and high, all the way around */
    var h = 0.36 + ((i * 7) % N + 0.5) / N * 0.68, a = i * 2.39996 + r() * 0.3, rad = 0.43 * (1 - (h - 0.2) / 1.04) + 0.05;
    var o = treeOrn(i); o.position.set(Math.cos(a) * rad, h, Math.sin(a) * rad); o.rotation.y = -a + Math.PI / 2;
    o.visible = false; tg.add(o); TREE_O.push(o);
  }
  tg.children.forEach(function(o){ if (o.geometry === G.sph && Math.abs(o.position.y - 1.22) < 0.01) TREE.ball = o; });
  if (TREE.ball) TREE.ball.visible = false;
  var sg = new T.Group(), sm = new T.MeshBasicMaterial({ color:0xffd36b, toneMapped:false }), shp = new T.Shape();
  for (var k = 0; k < 10; k++) { var ra = k % 2 ? 0.035 : 0.085, an = Math.PI / 2 + k * Math.PI / 5; if (k) shp.lineTo(Math.cos(an) * ra, Math.sin(an) * ra); else shp.moveTo(Math.cos(an) * ra, Math.sin(an) * ra); }
  var stm = new T.Mesh(new T.ExtrudeGeometry(shp, { depth:0.02, bevelEnabled:false }), sm); stm.position.z = -0.01; sg.add(stm);
  sg.position.set(0, 1.27, 0); sg.visible = false; tg.add(sg); TREE.star = sg;
}
function treeDraw(t){
  if (SEASON !== "christmas" || !seasonFx.tree2) return;
  treeBuild();
  var today = TREE.day === dayKey() ? TREE.hung.filter(function(h){ return h <= t; }).length : 0;
  var n = Math.min(TREE_O.length, treeBase() + today);
  for (var i = 0; i < TREE_O.length; i++) TREE_O[i].visible = i < n;
  var sd = treeStarDay(), starUp = sd === 2 || (sd === 1 && TREE.starAt && t >= TREE.starAt);
  TREE.star.visible = !!starUp;
  TREE.star.rotation.y = t * 0.6;
  /* today's ornament in the hand while walking over and reaching up (a copy of the one about to appear) */
  var C = TREE.cur, p = C && C.p, b = p && p.rig && p.rig.b, tr = p && p.trip;
  var show = !!(tr && tr.tree && !tr.back && b && p.root.visible && n < TREE_O.length && !(TREE.hung.length && TREE.hung[TREE.hung.length - 1] <= t));
  if (show) {
    if (TREE_HAND_I !== n) { if (TREE_HAND) scene.remove(TREE_HAND); TREE_HAND = treeOrn(n); TREE_HAND.scale.setScalar(1.25); scene.add(TREE_HAND); TREE_HAND_I = n; }
    b.RightHand.getWorldPosition(_fa); b.RightHandMiddle1.getWorldPosition(_fb);
    TREE_HAND.position.copy(_fa).lerp(_fb, 0.9);
    TREE_HAND.rotation.y = p.root.rotation.y;
  }
  if (TREE_HAND) TREE_HAND.visible = show;
}

/* 3. a phone call on the move: someone stands up with the phone at the ear, walks to the end of the aisle talking,
   stops there for a bit, and walks back still on the phone */
var PCALL = { day:-1, slots:[], k:0, cur:null }, PCALL_TEST = /[?&]phonewalk=1/.test(location.search || "");
window.__pcall = function(){ var C = PCALL.cur; return { slots:PCALL.slots.map(function(x){ return fmtH(x / 3600); }), k:PCALL.k, who:C && C.p.id, u:C ? +(WT() - C.t0).toFixed(1) : null }; };
function pcallTick(t, dk){
  evSlots(PCALL, "phonewalk", dk, 3, PCALL_TEST);
  if (PCALL.cur) return evRun(PCALL, t);
  if (!evNext(PCALL, t, PCALL_TEST) || evBusy()) return;
  var free = evFree(t, PCALL_TEST);
  if (!free.length) return;
  PCALL.k++;
  var p = free[Math.floor(R() * free.length)], T0 = Math.ceil(t) + 1;
  var C = PCALL.cur = { p:p, t0:T0, end:T0 + 120, script:[] };
  /* the far end of the aisle from the desk */
  var z = p.seat.z > 1.2 ? -2.6 : 4.9;
  sayLater(p, choose(["Hello? Yes, hi!", "Hey! Yeah, I can talk.", "Oh hi! One sec, let me get up."]), T0 + 0.4, 2.4);
  C.script.push([T0 + 1.2, function(){
    goSpot(p, WT(), new V3(0.15 * (p.side || 1), 0, z), new V3(0, 1.4, z + (z > 0 ? 2 : -2)), 50, "On the phone", "call", function(q, ta){
      /* 3 Dec (Luis): at least a minute, so the call goes on for about 50 s with the walk there and back */
      C.end = ta + 70;
      var PL = [["Mhm... mhm... yes.", "Can you hear me now?", "Wait, say that again?", "Sorry, you cut out for a second."],
        ["No, the other one. The other one!", "The blue file, not the red one.", "Yes, the version from this morning."],
        ["Yeah, totally.", "Ha! No way.", "Seriously? That's hilarious."],
        ["Hold on, let me find a quiet spot.", "It's a bit noisy in here, one sec.", "Let me step away from the printers."],
        ["Okay, so here's the thing...", "Right, so the plan is...", "Okay, listen to this."],
        ["No, no, Thursday works better.", "Can we push it to next week?", "Friday morning? Perfect."],
        ["Uh huh. Uh huh.", "Totally agree.", "That makes sense."],
        ["Wait, who said that?", "Are you sure about that?", "Since when?"],
        ["Okay, okay, I'll send it.", "I'll email it right after this.", "Give me ten minutes and it's in your inbox."],
        ["Okay, sounds good. Bye!", "Perfect, talk soon!", "Let me check and call you back."]];
      PL.forEach(function(arr, i){ sayLater(q, choose(arr), ta + 1 + i * 4.9, 2.8); });
    });
    p.walkPhone = false; p.walkCall = true;
  }]);
}
function pcallDue(T, next){ return evDue(PCALL, T, next); }
/* the phone in the hand during any call ("call" act) */
function callProp(p, b, on){
  if (!on) { if (p.callPh) p.callPh.visible = false; return; }
  if (!p.callPh) { p.callPh = new T.Mesh(G.box, M("#1b1d22", { roughness:0.35, metalness:0.4 })); p.callPh.scale.set(0.012, 0.13, 0.065); p.callPh.userData.dyn = true; scene.add(p.callPh); }
  b.RightHand.getWorldPosition(_fa); b.RightHandMiddle1.getWorldPosition(_fb); b.Head.getWorldPosition(_t);
  p.callPh.position.copy(_fa).lerp(_fb, 0.55).lerp(_t, 0.18);
  p.callPh.rotation.set(0, p.root.rotation.y + (p.swivel || 0), 0.25);
  p.callPh.visible = p.root.visible;
}

/* 4. fist bump: someone finishes a task, a little fist pump, and the closest colleague comes over for a fist bump */
var BUMP = { day:-1, slots:[], k:0, cur:null }, BUMP_TEST = /[?&]bump=1/.test(location.search || "");
window.__bump = function(){ var C = BUMP.cur; return { slots:BUMP.slots.map(function(x){ return fmtH(x / 3600); }), k:BUMP.k, a:C && C.a.id, b:C && C.b.id, bs:C && C.b.state, aa:C && C.a.act && C.a.act.n, bump:!!(C && C.a.act && C.a.act.bump && WT() > C.a.act.bump[0] && WT() < C.a.act.bump[1]), u:C ? +(WT() - C.t0).toFixed(1) : null }; };
function bumpTick(t, dk){
  evSlots(BUMP, "fistbump", dk, 3, BUMP_TEST);
  if (BUMP.cur) return evRun(BUMP, t);
  if (!evNext(BUMP, t, BUMP_TEST) || evBusy()) return;
  var free = evFree(t, BUMP_TEST);
  if (free.length < 2) return;
  var A = free[Math.floor(R() * free.length)], B = evNear(A, free, 4.5)[0];
  if (!B) return;
  BUMP.k++;
  var T0 = Math.ceil(t) + 1, C = BUMP.cur = { a:A, b:B, t0:T0, end:T0 + 80, script:[] };
  evHold(A, T0 + 70);
  C.script.push([T0 + 0.2, function(){ startAct(A, "fist", WT(), 1.8); }]);
  sayLater(A, choose(["Done!!", "Finally! It's live!", "Yesss, it works!", "And... sent!"]), T0 + 0.4, 2.2);
  sayLater(B, choose(["Wait, really? Nice!", "Ayyy!", "No way, it worked?"]), T0 + 2.4, 2.0);
  C.script.push([T0 + 3.4, function(){
    var sx = A.side || 1, spot = new V3(sx * 0.75, 0, A.seat.z + 0.45);
    goSpot(B, WT(), spot, new V3(A.seat.x, 1.05, A.seat.z), 44, "Fist bump!", "bump", function(q, ta){
      /* 3 Dec (Luis): at least a minute. After the bump they stay and talk about it */
      C.end = ta + 48;
      if (A.state === "sit") { startAct(A, "turn", ta - 0.6, 45, q); A.act.casual = true; A.act.bump = [ta + 1.1, ta + 3.3]; }
      sayLater(q, choose(["Up top! Well, fist.", "Let's gooo", "Boom!", "Teamwork!"]), ta + 1.2, 2.0);
      sayLater(A, choose(["Thank you thank you", "Couldn't have done it without coffee lol", "Big day!"]), ta + 3.4, 2.2);
      var BL = [[q, ["How long were you on that one?", "Was that the thing from last week?", "Okay, tell me everything."]],
        [A, ["Three days. Three. Days.", "Since Monday, no joke.", "Too long. Way too long."]],
        [q, ["What was the problem in the end?", "So what fixed it?", "Was it the thing I said? lol"]],
        [A, ["One little setting. One!", "A typo. A single typo.", "Honestly, I just restarted it."]],
        [q, ["Classic.", "It's always the small things.", "Of course it was."]],
        [A, ["I'm framing this screen.", "Somebody screenshot this, it works!", "I'm telling the whole team."]],
        [q, ["We should celebrate. Coffee on me.", "This calls for a snack.", "Lunch is on you now lol"]],
        [A, ["Deal. After lunch?", "Yes! Kitchen in ten.", "Fine, but I'm picking the place."]],
        [q, ["Okay, back to my desk. Proud of you!", "Alright, go enjoy it. Nice work!", "Okay champ, back to work lol"]]];
      BL.forEach(function(x, i){ sayLater(x[0], choose(x[1]), ta + 6.2 + i * 4.2, 2.8); });
    });
  }]);
}
function bumpDue(T, next){ return evDue(BUMP, T, next); }

/* 5. contagious yawn: one yawns, the neighbour catches it, then a third, and they all stretch it off */
var YAWN = { day:-1, slots:[], k:0, cur:null }, YAWN_TEST = /[?&]yawn=1/.test(location.search || "");
window.__yawn = function(){ var C = YAWN.cur; return { slots:YAWN.slots.map(function(x){ return fmtH(x / 3600); }), k:YAWN.k, who:C && C.team.map(function(q){ return q.id; }), u:C ? +(WT() - C.t0).toFixed(1) : null }; };
function yawnTick(t, dk){
  evSlots(YAWN, "yawnchain", dk, 2, YAWN_TEST);
  if (YAWN.cur) return evRun(YAWN, t);
  if (!evNext(YAWN, t, YAWN_TEST) || evBusy()) return;
  var free = evFree(t, YAWN_TEST);
  if (free.length < 2) return;
  var A = free[Math.floor(R() * free.length)], nb = evNear(A, free, 4.5).slice(0, 2);
  if (!nb.length) return;
  YAWN.k++;
  var team = [A].concat(nb), T0 = Math.ceil(t) + 1, C = YAWN.cur = { team:team, t0:T0, end:T0 + 62, script:[] };
  var L = [["Sorry lol", "Excuse me.", "Long day already..."],
           ["Stop, now I'm doing it too.", "Don't! It's contagious lol", "Why did you do that to me"],
           ["Why is everyone yawning?!", "Okay now me too lol", "It got me too!"]];
  team.forEach(function(q, i){
    evHold(q, T0 + 61);
    /* 3 Dec (Luis): at least a minute. A second wave of yawns half a minute later */
    C.script.push([T0 + 34 + i * 3.4, function(){ if (q.state === "sit") startAct(q, "yawn", WT(), 2.6); }]);
    C.script.push([T0 + i * 3.8, function(){ if (q.state === "sit") startAct(q, "yawn", WT(), 2.6); }]);
    sayLater(q, choose(L[i]), T0 + i * 3.8 + 2.7, 2.3);
    C.script.push([T0 + team.length * 3.8 + 1.2 + i * 0.3, function(){ if (q.state === "sit") startAct(q, "stretch", WT(), 3.2); }]);
  });
  sayLater(A, choose(["Coffee, anyone?", "Okay, stretch break!", "We need snacks."]), T0 + team.length * 3.8 + 1.6, 2.4);
  var Z = team[1] || A, Y = team[2] || A;
  sayLater(Z, choose(["What time did you go to bed?", "Late night?", "Did you sleep at all?"]), T0 + 19, 2.6);
  sayLater(A, choose(["Too late. One more episode, they said.", "Midnight. Bad idea.", "The dog woke me up at five."]), T0 + 22.4, 2.8);
  sayLater(Y, choose(["Same here. Don't look at me.", "I need a nap pod in here.", "Can we get a couch in the kitchen?"]), T0 + 26, 2.8);
  sayLater(Z, choose(["Okay, nobody yawn again.", "New rule: no yawning.", "Everyone, eyes open."]), T0 + 30, 2.6);
  sayLater(A, choose(["Too late lol", "Oh no, here it comes again.", "I can't help it!"]), T0 + 34.4, 2.4);
  sayLater(Z, choose(["Noooo, not again!", "Stop it lol", "I warned you!"]), T0 + 38.2, 2.4);
  sayLater(Y, choose(["Okay, I'm getting a coffee. Who's in?", "That's it, coffee time.", "I need fresh air."]), T0 + 43, 2.8);
  sayLater(A, choose(["Me! Get me a large one.", "Bring me one too, please.", "Make mine a double lol"]), T0 + 47, 2.6);
  sayLater(Z, choose(["Make it three.", "Same here.", "Coffee run for the whole row."]), T0 + 50.6, 2.4);
  sayLater(A, choose(["Okay, focus. We can do this.", "Back to work, sleepy team.", "Alright, eyes on the screen."]), T0 + 55, 2.8);
  evSort(C);
}
function yawnDue(T, next){ return evDue(YAWN, T, next); }

function ev5Tick(t, dk){ blkTick(t, dk); treeTick(t, dk); pcallTick(t, dk); bumpTick(t, dk); yawnTick(t, dk); }
function ev5Due(T, next){ return Math.min(evDue(BLK, T, next), treeDue(T, next), pcallDue(T, next), bumpDue(T, next), yawnDue(T, next)); }

/* ---------- a computer crashes: once a workday someone's screen goes blue, they call IT, Sam from IT walks over, asks the
   classic question, the screen comes back and he leaves. ?itfix=1 runs one now (this screen only). */
var ITFIX = { day:-1, at:0, done:false, cur:null }, ITFIX_LIVE = true, ITFIX_TEST = /[?&]itfix=1/.test(location.search || "");
window.__itfix = function(){ var C = ITFIX.cur; return { at:fmtH(ITFIX.at / 3600), done:ITFIX.done, ph:C && C.ph, v:C && C.v.id, sam:BY.itsam && BY.itsam.state }; };
function itfixSlot(dk){
  if (ITFIX.day === dk) return;
  ITFIX.day = dk; ITFIX.done = false;
  var r = wrng("itfix", dk);
  if (ITFIX_TEST) { var tz = torontoAt(WORLD_NOW()); ITFIX.at = tz.h * 3600 + tz.mi * 60 + tz.s + 15; }
  else ITFIX.at = ITFIX_LIVE ? (r() < 0.5 ? 9.8 + r() * 1.6 : 13.6 + r() * 1.8) * 3600 : 99 * 3600;
}
function itfixTick(t, dk){
  itfixSlot(dk);
  var C = ITFIX.cur, S = BY.itsam;
  if (!S) return;
  if (!C) {
    if (ITFIX.done || t < ITFIX.at || t > ITFIX.at + 2400 || DAY.closed) return;
    if (GUESTS.cur || S.state !== "gone" || teamCallNow() || GAME.cur || DRILL.cur || RACE.cur) return;
    var free = PEOPLE.filter(function(q){ return !q.remote && !q.guest && q.state === "sit" && !q.trip && !(q.busyUntil > t) && visAt(q, t) && !q.chatWith && !q.visitor && !q.answering && (ITFIX_TEST || !lunchNow(q)) && !(rollAt(q, t) > 0) && !(q.act && (q.act.plan || q.act.n === "vcall")); });
    if (!free.length) return;
    ITFIX.done = true;
    var V = free[Math.floor(R() * free.length)];
    C = ITFIX.cur = { v:V, ph:"broken", t0:t, bsod:true, script:[] };
    V.typeOn = false; V.decideAt = t + 600; NAPS[V.idx] = 0; V.busyUntil = t + 900; /* no other event takes them away while the screen is blue */
    GUESTS.cur = S;
    startAct(V, "facepalm", t + 0.4, 3);
    sayLater(V, choose(["Noooo. My computer just died.", "Blue screen. Of course. Right now.", "Are you kidding me? It just crashed."]), t + 0.8, 3);
    C.script.push([t + 4.5, function(t2){ startAct(V, "phone", t2, 6); sayLater(V, choose(["Hi Sam, my screen went blue again...", "Hey, it's me. My computer crashed. Can you come up?", "Hi IT, I've got a blue screen over here."]), t2 + 0.5, 3.4); }]);
    C.script.push([t + 9, function(t2){
      var spot = new V3(V.side * 0.95, 0, V.seat.z + 0.3);
      goSpot(S, t2, spot, new V3(V.seat.x + V.side * 0.5, 1, V.seat.z), 900, "Fixing " + V.name + "'s computer", null, null, null);
      C.ph = "coming";
    }]);
    return;
  }
  while (C.script.length && C.script[0][0] <= t) C.script.shift()[1](t);
  /* no typing on a blue screen: hands off the keyboard between the reactions */
  if (C.bsod && !C.v.act && C.v.state === "sit") { C.v.typeOn = false; C.v.act = { n:"crash", t0:t, dur:3, target:null }; }
  if (C.ph === "coming" && S.state === "stay") {
    V = C.v;
    C.ph = "fixing";
    /* 3 Dec (Luis): at least a minute. Sam tries a couple of things before the restart works */
    startAct(V, "turn", t, 40, S);
    startAct(S, "point", t + 1, 9);
    sayLater(S, choose(["Okay, let's take a look.", "Alright, what did it do?", "Let me see."]), t + 0.6, 2.6);
    sayLater(S, "Have you tried turning it off and on again?", t + 4.2, 3.2);
    sayLater(V, choose(["...No.", "Maybe? No.", "Is that a trick question?"]), t + 7.8, 2.4);
    sayLater(S, choose(["Okay, let's check the cables first.", "Hmm. Let me look at the back.", "First, what were you doing when it happened?"]), t + 11, 2.8);
    sayLater(V, choose(["Just opening a file! I swear.", "Nothing! I was typing.", "I clicked one thing. One!"]), t + 14.4, 2.6);
    C.script.push([t + 16, function(t2){ startAct(S, "point", t2, 8); }]);
    sayLater(S, choose(["Cables look fine. Hmm.", "That's a new one.", "Okay, interesting..."]), t + 18, 2.6);
    sayLater(V, choose(["Is it bad? Tell me it's not bad.", "Did I break it?", "Please say my files are okay."]), t + 21.4, 2.6);
    sayLater(S, choose(["Your files are fine. Probably lol", "Relax, I've seen worse.", "Nothing is broken. Yet."]), t + 24.8, 2.6);
    sayLater(S, "Okay. Let's try the classic.", t + 28.2, 2.4);
    C.script.push([t + 29, function(t2){ startAct(S, "point", t2, 6); }]);
    C.script.push([t + 31, function(t2){ C.bsod = false; sayLater(S, choose(["There you go. All fixed.", "Back to normal. You're welcome lol", "Restarted. Good as new."]), t2 + 0.3, 2.8); }]);
    C.script.push([t + 34.5, function(t2){ sayLater(V, choose(["You're a lifesaver, Sam!", "Thank you so much!", "What would we do without IT?"]), t2, 2.6); }]);
    C.script.push([t + 38, function(t2){ sayLater(S, choose(["Save your work more often, okay?", "And maybe restart it once a week lol", "Call me if it does it again."]), t2, 2.8); }]);
    C.script.push([t + 41.5, function(t2){ sayLater(V, choose(["Promise. Thanks again!", "Will do. You're the best.", "Deal!"]), t2, 2.4); }]);
    C.script.push([t + 44, function(t2){ if (S.state === "stay") setState(S, "stay", t2, 0.2); C.ph = "leaving"; V.busyUntil = 0; V.decideAt = t2 + 20; }]);
    return;
  }
  if (C.ph === "leaving" && S.state === "gone") ITFIX.cur = null;
  if (t > C.t0 + 600) { C.bsod = false; if (S.state === "gone") ITFIX.cur = null; }
}
function itfixDue(T, next){
  if (ITFIX.day !== dayKey()) return next;
  var C = ITFIX.cur;
  if (C) return C.script.length ? Math.max(next, Math.min(C.script[0][0], next + 1)) : next;
  if (ITFIX.done) return Infinity;
  return T < ITFIX.at ? ITFIX.at : T <= ITFIX.at + 2400 ? next : Infinity;
}
/* ---------- daily episodes (December): one storyline that runs through the whole workday ----------
   Each episode day has a list of beats at fixed hours. A beat waits (up to 25 min) until everyone in it is at their desk
   and free, then plays its steps: lines, walks to a spot, waiting for someone to arrive or to be back at the desk.
   Visitors never speak (no permission to portray them): what they say is told by someone from the team.
   ?ep=printer runs that episode on any date (this screen only). */
var EP = { day:-1, id:null, beats:[], k:0, cur:null, flood:0, taken:0, stack:null };
/* the office thermostat, on the left wall near the entrance (the Dec 4 episode is about it) */
var THERMO = { pos:new V3(-2.77, 1.42, 6.2), spot:new V3(-2.3, 0, 6.2), g:null };
var EP_DATES = { 20261203:"printer", 20261204:"thermo", 20261207:"cake", 20261208:"coffee", 20261209:"mug", 20261210:"printer2" };
var EP_TEST = ((location.search || "").match(/[?&]ep=(\w+)/) || [])[1];
window.__ep = function(){ var C = EP.cur; return { missed:EP.missed, eaten:EP.eaten, reveal:EP.reveal, cakeOn:!!(EP.cake && EP.cake.g.visible), id:EP.id, k:EP.k, n:EP.beats.length, cur:C ? fmtH(C.b.h) + " step " + C.i : null, flood:!!EP.flood, taken:!!EP.taken, h:+DAY.h.toFixed(3), says:SAYS.slice(-6).map(function(x){ return (x.p && x.p.id) + ": " + x.text; }), carla:BY.carla && BY.carla.state, sam:BY.itsam && BY.itsam.state }; };
function epOk(q, t){ return q && !q.remote && q.state === "sit" && !q.trip && visAt(q, t) && !q.chatWith && !q.answering && !(q.busyUntil > t) && !(rollAt(q, t) > 0) && !(q.act && (q.act.plan || q.act.n === "vcall")); }
function epSlots(dk){
  if (EP.day === dk) return;
  EP.day = dk; EP.k = 0; EP.missed = []; EP.cur = null; EP.flood = 0; EP.taken = 0; EP.eaten = 0; EP.reveal = false;
  EP.id = EP_TEST || EP_DATES[worldDateKey()] || null;
  EP.beats = EP.id && EP_SCRIPTS[EP.id] ? EP_SCRIPTS[EP.id].slice().sort(function(a, b){ return a.h - b.h; }) : [];
}
/* 10 Dec: someone in a beat is working from home or out today. Instead of losing the beat, someone free in the office
   takes their part (never Luis or Allyson as a stand in, and never a visitor). Same pick on every screen (it uses R) */
function epSub(b, t){
  var out = b.who.filter(function(id){ var q = BY[id]; return !q || q.remote || homeNow(q); });
  if (!out.length) return null;
  var pool = PEOPLE.filter(function(q){ return !q.guest && !q.remote && q.id !== "luis" && q.id !== "allyson" && b.who.indexOf(q.id) < 0 && !homeNow(q); });
  if (pool.length < out.length) return null;
  var map = {};
  out.forEach(function(id){ var k = Math.floor(R() * pool.length); map[id] = pool[k].id; pool.splice(k, 1); });
  var sw = function(x){ return typeof x === "string" && map[x] ? map[x] : x; };
  return { h:b.h, sub:true, who:b.who.map(sw), guest:b.guest, miss:b.miss, s:b.s.map(function(st){ return st.map(sw); }) };
}
function epIsPrinter(){ return EP.id === "printer" || EP.id === "printer2"; }
function epPrinterDown(){ return epIsPrinter() && !EP.flood && EP.day === dayKey(); }
/* where a walk goes: a spot and what to face */
function epWhere(q, w, off){
  if (w === "printer") { var pr = LIFE.printers[1]; return { spot:pr.spot.clone().add(new V3(off || 0, 0, 0)), face:pr.g.position.clone() }; }
  if (w === "cake") return { spot:LIFE.counter.spot.clone().add(new V3(off || 0, 0, 0)), face:LIFE.counter.g.position.clone().setY(0.9) };
  if (w === "coffee") return { spot:LIFE.counter.spot.clone().add(new V3(off || 0, 0, 0)), face:LIFE.counter.g.position.clone().setY(0.9) };
  if (w === "meeting") return { spot:new V3(3.2 + (off || 0), 0, 7.0), face:new V3(6, 1, 7.0) };
  if (w === "thermo") return { spot:THERMO.spot.clone().add(new V3(off || 0, 0, 0)), face:THERMO.pos.clone() };
  var o = BY[w]; return { spot:new V3(o.side * 0.95, 0, o.seat.z + 0.3), face:new V3(o.seat.x + o.side * 0.5, 1, o.seat.z) };
}
function epEnd(C, t){
  C.b.who.forEach(function(id){ var q = BY[id]; if (q) { q.busyUntil = 0; q.decideAt = Math.max(q.decideAt || 0, t + 20); } });
  EP.cur = null;
}
function epTick(t, dk){
  epSlots(dk);
  if (!EP.id) return;
  var C = EP.cur;
  if (!C) {
    var b = EP.beats[EP.k]; if (!b) return;
    var at = b.h * 3600;
    if (t > at + 1500) { EP.k++; (EP.missed = EP.missed || []).push(fmtH(b.h) + " " + b.who.join("+")); if (b.miss) b.miss(t); return; }
    if (t < at || DAY.closed || DRILL.cur || RACE.cur || GAME.cur || teamCallNow()) return;
    if (!b.sub) { var nb = epSub(b, t); if (nb) { b = EP.beats[EP.k] = nb; } }
    if (!b.who.every(function(id){ return epOk(BY[id], t); })) return;
    if (b.guest && (!BY[b.guest] || BY[b.guest].state !== "gone" || GUESTS.cur)) return;
    EP.k++;
    b.who.forEach(function(id){ var q = BY[id]; q.busyUntil = t + 900; q.decideAt = Math.max(q.decideAt || 0, t + 600); q.typeOn = false; NAPS[q.idx] = 0; });
    C = EP.cur = { b:b, i:0, next:t, t0:t };
  }
  for (var guard = 0; guard < 12 && EP.cur === C; guard++) {
    if (t - C.t0 > 480) { epEnd(C, t); return; }
    if (t < C.next) return;
    var s = C.b.s[C.i];
    if (!s) { epEnd(C, t); return; }
    var q = BY[s[1]];
    if (s[0] === "say") {
      var d = s[3] || 2.8;
      /* seated speakers turn toward the other person in the beat */
      var other = C.b.who.filter(function(id){ return id !== s[1]; }).map(function(id){ return BY[id]; })[0];
      if (q.state === "sit" && other && other.state === "sit" && !q.act) startAct(q, "turn", t, d + 0.6, other);
      sayLater(q, s[2], t, d);
      C.next = t + d + 0.9;
    } else if (s[0] === "walk") {
      var W = epWhere(q, s[2], s[6]);
      if (q.guest) GUESTS.cur = q;
      var tr = goSpot(q, t, W.spot, W.face, s[3], s[4], s[5] || null, null, null);
      if (s[7]) tr.seq = s[7];
    } else if (s[0] === "arrive") { if (q.state !== "stay") { C.next = t + 1; return; } }
    else if (s[0] === "back") { if (!(q.state === "sit" && !q.trip) && !(q.guest && q.state === "gone")) { C.next = t + 1; return; } }
    else if (s[0] === "wait") { C.next = t + s[1]; C.i++; continue; }
    else if (s[0] === "do") s[1](t, C);
    C.i++;
  }
}
function epDue(T, next){
  if (EP.day !== dayKey() || !EP.id) return next;
  var C = EP.cur;
  if (C) return Math.max(next, Math.min(C.next, next + 1));
  var b = EP.beats[EP.k];
  if (!b) return Infinity;
  return T < b.h * 3600 ? b.h * 3600 : next;
}
/* drawing: the printers blink amber all day ("warming up"), then print everything at once and a stack grows */
function thermoBuild(){
  var g = new T.Group(); g.position.copy(THERMO.pos); g.rotation.y = Math.PI / 2; scene.add(g);
  add(G.box, M("#ecebe6", { roughness:0.55 }), 0.11, 0.13, 0.025, 0, 0, 0, g, false);
  var scr = add(G.box, new T.MeshBasicMaterial({ color:0x9fd3ff, toneMapped:false }), 0.06, 0.035, 0.004, 0, 0.022, 0.014, g, false);
  add(G.cyl, M("#cfcdc6", { roughness:0.4 }), 0.022, 0.008, 0.022, 0, -0.035, 0.016, g, false).rotation.x = Math.PI / 2;
  elecReg(scr.material, 0.1);
  THERMO.g = g;
}
function epDraw(t){
  if (!THERMO.g && typeof scene !== "undefined") thermoBuild();
  cakeDraw();
  mugDraw();
  if (!epIsPrinter() || !LIFE.printers.length) { if (EP.stack) EP.stack.visible = false; return; }
  var pr1 = LIFE.printers[1];
  if (!EP.stack) { EP.stack = add(G.box, M("#f4f3ee", { roughness:0.75 }), 0.21, 0.1, 0.28, 0, 0.7, -0.3, pr1.g, false); EP.stack.userData.dyn = true; EP.stack.visible = false; }
  LIFE.printers.forEach(function(pr){
    if (!EP.flood) { pr.led.material.color.setHex(Math.sin(t * 2.4) > 0 ? 0xffa21a : 0x3d2606); pr.sheet.visible = false; return; }
    var u = t - EP.flood;
    if (pr === pr1 && u < 70 && !EP.taken) { pr.led.material.color.setHex(Math.sin(t * 10) > 0 ? 0x29c46b : 0x0d3d20); pr.sheet.visible = true; pr.sheet.position.z = -0.12 - 0.16 * ((u * 1.4) % 1); }
  });
  var h = EP.flood ? 0.012 + 0.1 * clamp((t - EP.flood) / 55, 0, 1) : 0;
  EP.stack.visible = !!EP.flood && !EP.taken;
  if (EP.stack.visible) { EP.stack.scale.y = h / 0.1; EP.stack.position.y = 0.668 + h / 2; }
}
/* the Dec 7 mystery cake: on the counter by the printers, 8 slices that go one by one, crumbs at the end */
function cakeDraw(){
  if (!LIFE.counter) return;
  if (!EP.cake) {
    var g = new T.Group(); g.position.set(-0.11, 0.79, -0.03); g.scale.setScalar(1.3); LIFE.counter.g.add(g);
    var plate = new T.Mesh(new T.CylinderGeometry(0.14, 0.13, 0.012, 28), M("#f4f4f2", { roughness:0.35 })); plate.position.y = 0.006; g.add(plate);
    var sponge = M("#5b3420", { roughness:0.8 }), icing = M("#f7e9ef", { roughness:0.5 }), rose = M("#e2708f", { roughness:0.5 });
    var sl = [];
    for (var i = 0; i < 8; i++) {
      var w = new T.Group(); g.add(w);
      var a0 = i * Math.PI / 4;
      var b = new T.Mesh(new T.CylinderGeometry(0.12, 0.12, 0.075, 6, 1, false, a0, Math.PI / 4), sponge); b.position.y = 0.05; w.add(b);
      var top = new T.Mesh(new T.CylinderGeometry(0.122, 0.122, 0.014, 6, 1, false, a0, Math.PI / 4), icing); top.position.y = 0.094; w.add(top);
      var am = a0 + Math.PI / 8, r = new T.Mesh(new T.SphereGeometry(0.014, 10, 8), rose); r.position.set(Math.sin(am) * 0.09, 0.107, Math.cos(am) * 0.09); w.add(r);
      sl.push(w);
    }
    var cr = new T.Group(); g.add(cr);
    for (var j = 0; j < 9; j++) { var c = new T.Mesh(new T.BoxGeometry(0.012, 0.008, 0.012), sponge); c.position.set(Math.cos(j * 2.1) * 0.06 * (1 + j % 3) / 2, 0.016, Math.sin(j * 2.1) * 0.06 * (1 + j % 3) / 2); cr.add(c); }
    g.traverse(function(o){ o.userData.dyn = true; });
    EP.cake = { g:g, sl:sl, cr:cr };
  }
  var on = EP.id === "cake";
  EP.cake.g.visible = on;
  if (!on) return;
  var left = 8 - (EP.eaten || 0);
  EP.cake.sl.forEach(function(w, i){ w.visible = i < left; });
  EP.cake.cr.visible = left <= 0;
}
function epEat(n){ return ["do", function(){ EP.eaten = Math.min(8, (EP.eaten || 0) + (n || 1)); }]; }
function epAte(n){ return function(){ EP.eaten = Math.min(8, (EP.eaten || 0) + (n || 1)); }; }
/* the Dec 9 lost mug: Olivia's blue mug turns up in the dishwasher, it sits on the counter until she takes it */
function mugDraw(){
  if (!LIFE.counter) return;
  if (!EP.mug) {
    var g = new T.Group(); g.position.set(0.12, 0.79, -0.08); LIFE.counter.g.add(g);
    var blue = M("#2f6fd0", { roughness:0.35 }), white = M("#f4f4f2", { roughness:0.35 });
    var body = new T.Mesh(new T.CylinderGeometry(0.042, 0.038, 0.1, 22), blue); body.position.y = 0.05; g.add(body);
    var h = new T.Mesh(new T.TorusGeometry(0.026, 0.008, 8, 16), white); h.position.set(0.05, 0.052, 0); g.add(h);
    g.traverse(function(o){ o.userData.dyn = true; });
    EP.mug = { g:g };
  }
  EP.mug.g.visible = EP.id === "mug" && EP.day === dayKey() && !!EP.reveal && !EP.taken;
}
var EP_SCRIPTS = {};
EP_SCRIPTS.printer = [
  { h:8.67, who:["carla", "debbie"], s:[["say", "carla", "Big day today! Two hundred event brochures to print."], ["say", "debbie", "Ooh, good luck. The printer's been a little moody this week."], ["say", "carla", "Then I'll ask it nicely lol"]] },
  { h:9.08, who:["olivia", "erica"], s:[["walk", "olivia", "printer", 9, "Waiting for a printout"], ["back", "olivia"], ["say", "erica", "Got your printout?"], ["say", "olivia", "It says printing. It's just... not printing lol", 3.2]] },
  { h:9.5, who:["carla", "stephanie"], s:[["walk", "carla", "printer", 10, "Printing the event brochures"], ["back", "carla"], ["say", "stephanie", "Any luck?"], ["say", "carla", "Not yet. It's warming up."]] },
  { h:10.0, who:["erica", "allyson"], s:[["walk", "erica", "printer", 4, "Sending a printout on the way to a meeting"], ["arrive", "erica"], ["say", "erica", "I'll grab it after my meeting!"], ["back", "erica"]] },
  { h:10.5, who:["stephanie", "debbie"], s:[["walk", "stephanie", "printer", 8, "Waiting for a printout"], ["back", "stephanie"], ["say", "debbie", "Anything?"], ["say", "stephanie", "It's warming up lol"]] },
  { h:10.92, who:["debbie", "olivia"], s:[["say", "debbie", "Has anyone actually gotten anything out of that printer today?", 3.2], ["say", "olivia", "Not yet!"], ["say", "debbie", "Me neither. I didn't send anything, I was just curious lol", 3.4]] },
  { h:11.42, who:["carla", "olivia"], s:[["walk", "carla", "printer", 12, "Refilling the printer paper", "fixprinter"], ["back", "carla"], ["say", "carla", "It asked for paper in tray 2, so I filled it. Now it wants tray 3.", 3.6], ["say", "olivia", "We have a tray 3?"], ["say", "carla", "Apparently we do now lol"]] },
  { h:11.83, who:["carla", "allyson"], s:[["say", "carla", "Allyson, is there another printer we can use?"], ["say", "allyson", "There's one upstairs!"], ["say", "carla", "Does that one work?"], ["say", "allyson", "I think it's been warming up since October lol", 3.2]] },
  { h:12.4, who:["olivia", "luis"], s:[["say", "olivia", "Luis, could you take a quick look at the printer?"], ["say", "luis", "Sure, let me try."], ["walk", "luis", "printer", 11, "Taking a look at the printer", "fixprinter"], ["back", "luis"], ["say", "luis", "Good news. It's warming up lol"], ["say", "olivia", "Thanks for trying!"]] },
  { h:13.25, who:["carla", "debbie"], s:[["say", "carla", "I called IT. Sam's coming right after lunch."], ["say", "debbie", "Fingers crossed!"], ["say", "carla", "Toes too lol"]] },
  { h:13.75, who:["carla", "debbie"], s:[["say", "carla", "Nolan just asked if the brochures are ready."], ["say", "debbie", "What did you say?"], ["say", "carla", "Almost! Very, very almost lol"]] },
  { h:14.17, who:["carla", "erica"], guest:"itsam", s:[["walk", "itsam", "printer", 30, "Fixing the printer", "fixprinter"], ["arrive", "itsam"], ["walk", "carla", "printer", 24, "Watching Sam fix the printer", null, 0.65], ["arrive", "carla"], ["wait", 5], ["say", "carla", "Oh, there was a sheet stuck in there!"], ["say", "carla", "It's a meeting agenda... ten o'clock?"], ["say", "erica", "Oh, that's mine! lol"], ["wait", 2], ["say", "carla", "Thanks Sam!"], ["back", "carla"]] },
  { h:14.42, who:["debbie", "carla"], s:[["say", "debbie", "So, is it fixed?"], ["say", "carla", "Sam says give it a minute."], ["say", "debbie", "We can do a minute lol"]] },
  { h:14.67, who:["carla", "stephanie"], s:[["walk", "carla", "printer", 10, "Printing the event brochures, again"], ["back", "carla"], ["say", "stephanie", "Warming up?"], ["say", "carla", "Still warming up lol"]] },
  { h:15.25, who:["olivia", "debbie"], s:[["say", "olivia", "I sent mine at nine. Is it still in line?"], ["say", "debbie", "I think everyone's is lol"]] },
  { h:15.67, who:["carla", "debbie", "olivia"], miss:function(t){ if (!EP.flood) EP.flood = t; EP.taken = t; },
    s:[["do", function(t){ EP.flood = t; }], ["wait", 4], ["say", "debbie", "Wait... is that the printer?"], ["say", "carla", "It's printing!!"],
       ["walk", "carla", "printer", 40, "Picking up two hundred brochures"], ["arrive", "carla"], ["wait", 38], ["do", function(t){ EP.taken = t; BY.carla.carryPaper = true; }], ["back", "carla"],
       ["say", "carla", "Two hundred brochures!"], ["say", "olivia", "Anything else in there?"], ["say", "carla", "Everything else too. Twice lol"]] },
  { h:16.0, who:["carla", "olivia"], s:[["do", function(){ BY.carla.carryPaper = true; }], ["walk", "carla", "olivia", 7, "Handing out printouts"], ["arrive", "carla"], ["say", "carla", "Here's yours. And here's yours again lol"], ["say", "olivia", "Thank you! Both of them lol"], ["back", "carla"]] },
  { h:16.33, who:["erica", "allyson"], s:[["walk", "erica", "printer", 5, "Picking up a printout"], ["arrive", "erica"], ["say", "erica", "My agenda! Perfect timing."], ["do", function(){ BY.erica.carryPaper = true; }], ["back", "erica"], ["say", "allyson", "For the ten o'clock? lol"], ["say", "erica", "Better late than never lol"]] }
];
EP_SCRIPTS.thermo = [
  { h:8.58, who:["debbie", "olivia"], s:[["say", "debbie", "Is it cold in here, or is it just me?"], ["say", "olivia", "It's a little chilly!"], ["say", "debbie", "Okay good, it's not just me lol"]] },
  { h:9.0, who:["debbie"], s:[["walk", "debbie", "thermo", 6, "Turning up the heat", "point"], ["back", "debbie"], ["say", "debbie", "Twenty three. You're welcome, everyone lol"]] },
  { h:9.42, who:["stephanie"], s:[["walk", "stephanie", "thermo", 6, "Turning down the heat", "point"], ["back", "stephanie"], ["say", "stephanie", "Twenty. Much better."]] },
  { h:9.92, who:["olivia", "carla"], s:[["say", "olivia", "Is it warmer in here?"], ["say", "carla", "Hmm, not really."], ["say", "olivia", "Colder?"], ["say", "carla", "Also not really."], ["say", "olivia", "Perfect then lol"]] },
  { h:10.33, who:["erica", "allyson"], s:[["walk", "erica", "thermo", 4, "Adjusting the thermostat on the way to a meeting", "point"], ["arrive", "erica"], ["say", "erica", "Just a little!"], ["back", "erica"], ["say", "allyson", "Up or down?"], ["say", "erica", "Yes lol"]] },
  { h:10.83, who:["carla", "debbie"], s:[["walk", "carla", "thermo", 6, "Turning down the heat", "point"], ["back", "carla"], ["say", "carla", "Twenty one. It feels like summer in here!"], ["say", "debbie", "Summer where? lol"]] },
  { h:11.33, who:["debbie", "stephanie"], s:[["say", "debbie", "I'm still wearing my coat."], ["say", "stephanie", "I'm in short sleeves."], ["say", "debbie", "Same office!"], ["say", "stephanie", "Same office lol"]] },
  { h:11.75, who:["debbie", "luis"], s:[["say", "debbie", "Luis, hot or cold?"], ["say", "luis", "Honestly? I hadn't noticed. Feels nice lol", 3.2], ["say", "debbie", "Lucky you!"]] },
  { h:12.5, who:["stephanie", "debbie"], s:[["say", "stephanie", "Hana stopped by and said it felt warm in here."], ["say", "debbie", "Warm?? lol"], ["say", "stephanie", "I'm on Hana's team now lol"]] },
  { h:13.08, who:["debbie", "stephanie"], s:[["walk", "debbie", "thermo", 4, "Turning up the heat", "point"], ["arrive", "debbie"], ["say", "debbie", "Twenty five."], ["walk", "stephanie", "thermo", 5, "Turning down the heat", "point", 0.55], ["wait", 4], ["say", "debbie", "Hi!"], ["say", "stephanie", "Hi! lol"], ["arrive", "stephanie"], ["say", "stephanie", "Nineteen."], ["back", "stephanie"], ["back", "debbie"]] },
  { h:13.58, who:["erica", "debbie"], s:[["say", "erica", "Tessa says she can bring us a heater from the showroom."], ["say", "debbie", "Yes please!"], ["say", "erica", "We do make heaters, after all lol"]] },
  { h:14.0, who:["erica", "debbie", "stephanie"], s:[["say", "erica", "Okay team, twenty two for everyone?"], ["say", "debbie", "Deal!"], ["say", "stephanie", "Deal!"]] },
  { h:14.33, who:["debbie", "stephanie"], s:[["walk", "debbie", "thermo", 3, "Turning up the heat, just a little", "point"], ["back", "debbie"], ["say", "stephanie", "Debbieee lol"], ["say", "debbie", "Just half a degree! lol"]] },
  { h:14.75, who:["debbie", "stephanie"], guest:"itsam", s:[["walk", "itsam", "thermo", 28, "Checking the thermostat", "fixprinter"], ["arrive", "itsam"], ["walk", "debbie", "thermo", 16, "Watching Sam check the thermostat", null, 0.6], ["arrive", "debbie"], ["wait", 8], ["say", "debbie", "Wait, really? Thanks Sam!"], ["back", "debbie"],
     ["say", "debbie", "Sam says it was never connected to anything lol", 3.2], ["say", "stephanie", "Wait, all day?"], ["say", "debbie", "All day lol"]] },
  { h:15.25, who:["stephanie", "debbie"], s:[["say", "stephanie", "I really felt it go down though."], ["say", "debbie", "And I felt it go up lol"]] },
  { h:15.75, who:["olivia", "carla"], s:[["say", "olivia", "Should we tell Erica?"], ["say", "carla", "She's in a meeting. Let's tell her Monday lol"]] },
  { h:16.25, who:["debbie", "stephanie"], s:[["walk", "debbie", "thermo", 4, "Turning up the heat for Monday", "point"], ["back", "debbie"], ["say", "stephanie", "You know it's not connected, right? lol"], ["say", "debbie", "I know. It's for Monday lol"]] }
];
EP_SCRIPTS.cake = [
  { h:8.5, who:["debbie", "olivia"], s:[["say", "debbie", "Did you see? There's a cake on the counter by the printers.", 3.4], ["say", "olivia", "A whole cake? Whose is it?"], ["say", "debbie", "No idea. No note, nothing."], ["say", "olivia", "A mystery cake. I like it already lol"]] },
  { h:8.75, who:["carla", "stephanie"], s:[["walk", "carla", "cake", 9, "Looking at the mystery cake", "point"], ["back", "carla"], ["say", "stephanie", "Well? What kind is it?"], ["say", "carla", "Chocolate. With little pink roses on top.", 3.2], ["say", "stephanie", "Roses? Is it someone's birthday?"], ["say", "carla", "No name anywhere. I checked twice lol"], ["say", "stephanie", "Twice? lol"], ["say", "carla", "It's a very nice cake, okay? lol"]] },
  { h:9.0, who:["erica", "allyson"], s:[["say", "erica", "Is it someone's birthday today?"], ["say", "allyson", "Not that I know of. Why?"], ["say", "erica", "There's a cake by the printers and nobody knows whose it is.", 3.6], ["say", "allyson", "Oh! Is it a nice one?"], ["say", "erica", "Very nice. Nobody's touched it yet."], ["say", "allyson", "Hmm. Interesting lol"]] },
  { h:9.25, who:["olivia", "luis"], s:[["say", "olivia", "Luis, did you bring the cake?"], ["say", "luis", "What cake?"], ["say", "olivia", "The one by the printers! Chocolate, pink roses.", 3.2], ["say", "luis", "Not me. But now I really want to know lol"], ["say", "olivia", "Join the club lol"]] },
  { h:9.5, who:["stephanie", "debbie"], s:[["walk", "stephanie", "cake", 8, "Taking a look at the cake", "point"], ["back", "stephanie"], ["say", "debbie", "Did you take a piece?"], ["say", "stephanie", "No way. What if it's for a meeting?", 3.2], ["say", "debbie", "Good point. Nobody touch it."], ["say", "stephanie", "Nobody touch it lol"]] },
  { h:9.75, who:["carla", "olivia", "debbie"], s:[["say", "carla", "Okay, theories. Who brought the cake?"], ["say", "olivia", "Someone's leaving and it's a surprise?", 3.2], ["say", "debbie", "Or a work anniversary?"], ["say", "carla", "Or a client sent it to say thanks!", 3.2], ["say", "olivia", "Then it's for everyone, right?"], ["say", "debbie", "Maybe. But what if it isn't?"], ["say", "carla", "Then we wait. We're good at waiting lol"]] },
  { h:10.0, who:["erica", "allyson"], s:[["walk", "erica", "cake", 5, "Checking the cake on the way to a meeting", "point"], ["arrive", "erica"], ["say", "erica", "Still no note!"], ["back", "erica"], ["say", "allyson", "Any clues?"], ["say", "erica", "Just a lot of frosting lol"], ["say", "allyson", "The best kind of clue lol"]] },
  { h:10.25, who:["debbie", "olivia"], miss:epAte(1), s:[["walk", "debbie", "cake", 10, "Getting paper from the counter"], ["arrive", "debbie"], ["wait", 6], epEat(1), ["back", "debbie"], ["say", "olivia", "Is the cake still there?"], ["say", "debbie", "Still there. Still looking amazing.", 3.2], ["say", "olivia", "And nobody's brave enough to try it?"], ["say", "debbie", "Nobody lol"]] },
  { h:10.6, who:["stephanie", "carla"], s:[["say", "stephanie", "Is it just me, or is the cake a little smaller?", 3.4], ["say", "carla", "Really? I don't think so."], ["say", "stephanie", "Hmm. Maybe it's the angle."], ["say", "carla", "It's definitely the angle lol"]] },
  { h:11.0, who:["carla", "stephanie"], miss:epAte(1), s:[["walk", "carla", "cake", 10, "Refilling the printer paper"], ["arrive", "carla"], ["wait", 6], epEat(1), ["back", "carla"], ["say", "stephanie", "So? Any news on the cake?"], ["say", "carla", "Nope. Nobody has touched it."], ["say", "stephanie", "Not even a tiny bit?"], ["say", "carla", "Not even a tiny bit lol"]] },
  { h:11.33, who:["erica", "debbie", "olivia"], s:[["say", "erica", "Okay, I have to ask. Whose cake is that?"], ["say", "debbie", "We've been asking all morning!"], ["say", "olivia", "Nobody knows. It just appeared.", 3.0], ["say", "erica", "Should I send an email to the team?"], ["say", "debbie", "And say what? Found, one cake? lol", 3.0], ["say", "erica", "Subject line: is this yours? lol"], ["say", "olivia", "I would open that email so fast lol"]] },
  { h:11.75, who:["olivia", "luis"], miss:epAte(1), s:[["walk", "olivia", "cake", 9, "Grabbing sticky notes from the counter"], ["arrive", "olivia"], ["wait", 5], epEat(1), ["back", "olivia"], ["say", "luis", "Did you find out whose cake it is?"], ["say", "olivia", "Not yet. It's still sitting there, all alone.", 3.2], ["say", "luis", "Poor cake lol"], ["say", "olivia", "Poor cake lol"]] },
  { h:12.08, who:["debbie", "stephanie"], s:[["say", "debbie", "Okay, the cake is definitely smaller."], ["say", "stephanie", "I told you! I said it this morning.", 3.0], ["say", "debbie", "So somebody is eating it."], ["say", "stephanie", "Not me!"], ["say", "debbie", "Not me either! lol"], ["say", "stephanie", "Then who?? lol"]] },
  { h:12.5, who:["stephanie", "carla"], miss:epAte(1), s:[["walk", "stephanie", "cake", 9, "Getting a napkin from the counter"], ["arrive", "stephanie"], ["wait", 5], epEat(1), ["back", "stephanie"], ["say", "carla", "Lunch time. Anyone thinking about the cake?"], ["say", "stephanie", "Me? Not at all lol"], ["say", "carla", "Me neither. Not even a little lol"]] },
  { h:12.83, who:["allyson", "erica"], s:[["say", "allyson", "Busy morning! I've barely left my desk."], ["say", "erica", "So you missed the whole cake mystery?"], ["say", "allyson", "The cake by the printers? Is it good?", 3.2], ["say", "erica", "Nobody knows! Nobody's tried it."], ["say", "allyson", "Really? Huh."], ["say", "erica", "I know. Such a shame lol"]] },
  { h:13.25, who:["erica", "debbie"], miss:epAte(1), s:[["walk", "erica", "cake", 9, "Checking the printer"], ["arrive", "erica"], ["wait", 5], epEat(1), ["back", "erica"], ["say", "debbie", "Erica! You went to the cake!"], ["say", "erica", "I went to the printer. The cake just happens to be there lol", 3.6], ["say", "debbie", "Fair enough lol"]] },
  { h:13.58, who:["carla", "olivia", "stephanie"], s:[["say", "carla", "Should we make a sign? Whose cake is this?", 3.2], ["say", "olivia", "With a big question mark!"], ["say", "stephanie", "And a pen, so the owner can sign it."], ["say", "carla", "I love it."], ["say", "olivia", "Nobody's going to sign it lol"], ["say", "stephanie", "Nobody's going to sign it lol"]] },
  { h:14.0, who:["luis", "olivia"], miss:epAte(1), s:[["walk", "luis", "cake", 9, "Getting printer paper"], ["arrive", "luis"], ["wait", 5], epEat(1), ["back", "luis"], ["say", "olivia", "Luis, you were at the counter. Did you try it?", 3.2], ["say", "luis", "I just looked at it. From very close lol"], ["say", "olivia", "Respect lol"]] },
  { h:14.33, who:["debbie", "stephanie", "erica"], s:[["say", "debbie", "There are like two slices left."], ["say", "erica", "Two?? It was a whole cake this morning!"], ["say", "stephanie", "And nobody has had any, right?"], ["say", "debbie", "Right."], ["say", "erica", "Right."], ["say", "stephanie", "Right lol"]] },
  { h:14.75, who:["debbie", "olivia"], s:[["walk", "debbie", "cake", 7, "Counting the slices"], ["back", "debbie"], ["say", "olivia", "How many left now?"], ["say", "debbie", "Two. I counted. Only counted lol"], ["say", "olivia", "Just counted lol"]] },
  { h:15.08, who:["carla", "erica"], s:[["say", "carla", "If the owner comes back now, what do we tell them?", 3.2], ["say", "erica", "That it was a very popular cake lol"], ["say", "carla", "Very, very popular lol"]] },
  { h:15.42, who:["carla", "olivia"], miss:epAte(2), s:[["walk", "carla", "cake", 14, "Solving the cake mystery"], ["walk", "olivia", "cake", 12, "Solving the cake mystery", null, 0.6], ["arrive", "carla"], ["arrive", "olivia"], ["say", "carla", "Last two. Want to split the mystery?"], ["say", "olivia", "Only to solve the case lol"], epEat(2), ["wait", 3], ["back", "carla"], ["back", "olivia"]] },
  { h:15.75, who:["stephanie", "debbie"], s:[["walk", "stephanie", "cake", 7, "Checking on the cake", "point"], ["arrive", "stephanie"], ["say", "stephanie", "It's gone. Only crumbs!"], ["back", "stephanie"], ["say", "debbie", "Gone gone?"], ["say", "stephanie", "Gone gone. And still no note lol"]] },
  { h:16.08, who:["allyson", "debbie", "carla", "olivia"], miss:function(){ EP.reveal = true; },
    s:[["say", "allyson", "Hey team, did anyone try the cake? I brought it this morning for everyone!", 4.0], ["do", function(){ EP.reveal = true; }], ["say", "debbie", "That was yours?!"], ["say", "allyson", "Of course! It's for the team. I just forgot the note lol", 3.6],
       ["say", "carla", "We spent the whole day trying to figure it out lol", 3.2], ["say", "olivia", "It was delicious, by the way!"], ["say", "allyson", "Wait, there's none left?"], ["say", "debbie", "Just crumbs. Very popular cake lol"], ["say", "allyson", "Next time I'm bringing two lol"]] },
  { h:16.33, who:["erica", "stephanie"], s:[["say", "erica", "So it was for everyone all along."], ["say", "stephanie", "And everyone had some."], ["say", "erica", "Without telling anyone lol"], ["say", "stephanie", "Best mystery ever lol"]] }
];
/* Luis, 7 Dec: double the talk, anyone who opens the office for 5 minutes has to get the cake story */
EP_SCRIPTS.cake = EP_SCRIPTS.cake.concat([
  { h:11.17, who:["olivia", "stephanie"], s:[["say", "olivia", "I walked past the cake again."], ["say", "stephanie", "And?"], ["say", "olivia", "Still there. Still no note."], ["say", "stephanie", "It's like a museum piece lol"], ["say", "olivia", "Look, don't touch lol"]] },
  { h:11.5, who:["carla", "debbie"], s:[["say", "carla", "What if it's a test? Like, who has the most self control?", 3.4], ["say", "debbie", "Then we're all winning lol"], ["say", "carla", "Are we though? lol"], ["say", "debbie", "Don't ask me that lol"]] },
  { h:11.9, who:["stephanie", "luis"], s:[["say", "stephanie", "Luis, cake theory. Go."], ["say", "luis", "A thank you from a dealer?"], ["say", "stephanie", "Ooh, that's a good one."], ["say", "luis", "Or someone just likes us lol"], ["say", "stephanie", "I'll take that one lol"]] },
  { h:12.25, who:["olivia", "carla"], s:[["say", "olivia", "I'm going to lunch. Text me if anyone claims the cake.", 3.4], ["say", "carla", "I'll send live updates lol"], ["say", "olivia", "Every slice lol"]] },
  { h:12.67, who:["debbie", "erica"], s:[["say", "debbie", "Erica, did you order a cake for something?"], ["say", "erica", "Not that I remember. Why?"], ["say", "debbie", "There's one by the printers. Nobody knows whose."], ["say", "erica", "Then I'm not touching it lol"], ["say", "debbie", "That's what everyone says lol"]] },
  { h:13.0, who:["carla", "stephanie"], s:[["say", "carla", "Half the cake is gone and nobody ate it."], ["say", "stephanie", "That's what I heard too."], ["say", "carla", "So where did it go?"], ["say", "stephanie", "Maybe Pixel? lol"], ["say", "carla", "Pixel can't reach the counter lol"]] },
  { h:13.42, who:["olivia", "luis"], s:[["say", "olivia", "Luis, how many slices left?"], ["say", "luis", "Let me see... three?"], ["say", "olivia", "Three?? There were five a minute ago!"], ["say", "luis", "Don't look at me lol"]] },
  { h:13.8, who:["debbie", "olivia"], s:[["say", "debbie", "I'm starting to feel sorry for the owner."], ["say", "olivia", "Me too. They'll come back to a tiny cake.", 3.2], ["say", "debbie", "We should leave them a nice note at least."], ["say", "olivia", "A note! The thing nobody else left lol"]] },
  { h:14.17, who:["erica", "carla"], s:[["say", "erica", "Is the cake thing still going on?"], ["say", "carla", "All day! We're close to solving it."], ["say", "erica", "Are we though?"], ["say", "carla", "No. Not at all lol"]] },
  { h:14.55, who:["stephanie", "luis"], s:[["say", "stephanie", "Okay, one more theory about the cake."], ["say", "luis", "Go."], ["say", "stephanie", "It's from Santa. Early delivery."], ["say", "luis", "Honestly that's the best one so far lol"]] },
  { h:14.92, who:["olivia", "debbie"], s:[["say", "olivia", "Two slices left. I can see them from here.", 3.2], ["say", "debbie", "Don't look. Be strong."], ["say", "olivia", "I'm so strong lol"], ["say", "debbie", "So strong lol"]] },
  { h:15.25, who:["stephanie", "erica"], s:[["say", "stephanie", "If nobody claims the cake by four, it's for everyone, right?", 3.6], ["say", "erica", "That sounds like a rule lol"], ["say", "stephanie", "It's a rule now lol"]] },
  { h:15.6, who:["debbie", "luis"], s:[["say", "debbie", "The cake is gone. Only crumbs."], ["say", "luis", "Gone? Who had the last piece?"], ["say", "debbie", "Nobody, apparently lol"], ["say", "luis", "Classic lol"]] },
  { h:15.92, who:["carla", "erica"], s:[["say", "carla", "Now we'll never know whose cake it was.", 3.0], ["say", "erica", "Some mysteries stay mysteries."], ["say", "carla", "Very deep, Erica lol"]] },
  { h:16.2, who:["luis", "olivia"], s:[["say", "olivia", "Did you hear? The cake was Allyson's!"], ["say", "luis", "For the team? All day?"], ["say", "olivia", "All day lol"], ["say", "luis", "And we just had to ask her lol"]] },
  { h:16.45, who:["debbie", "carla"], s:[["say", "debbie", "Same time next Monday? Mystery cake part two?", 3.2], ["say", "carla", "Only if it comes with a note lol"], ["say", "debbie", "Deal lol"]] }
]).sort(function(a, b){ return a.h - b.h; });
/* Dec 8 episode (Luis): The Coffee Machine. Out of coffee, nobody knows how to change it, everyone walks over and
   comes back with an empty cup. Payoff at 3:30: Debbie finds it's one button, the whole office lines up at once.
   EP.reveal = the machine works again. */
EP_SCRIPTS.coffee = [
  { h:8.22, who:["olivia", "debbie"], s:[["walk", "olivia", "coffee", 9, "Going for a coffee"], ["arrive", "olivia"], ["wait", 4], ["back", "olivia"], ["say", "debbie", "That was fast. Where's your coffee?"], ["say", "olivia", "The machine says it's empty. Red light, beeping, everything.", 3.4], ["say", "debbie", "Empty? It's not even nine lol"], ["say", "olivia", "I know! Worst way to start a Tuesday lol"]] },
  { h:8.6, who:["carla", "stephanie"], s:[["walk", "carla", "coffee", 9, "Going for a coffee"], ["arrive", "carla"], ["wait", 4], ["back", "carla"], ["say", "stephanie", "No coffee?"], ["say", "carla", "No coffee. It says replace the cartridge.", 3.0], ["say", "stephanie", "Do we know how to do that?"], ["say", "carla", "I was hoping you did lol"]] },
  { h:8.8, who:["luis", "olivia"], s:[["walk", "luis", "coffee", 9, "Trying the coffee machine"], ["arrive", "luis"], ["wait", 4], ["back", "luis"], ["say", "olivia", "Let me guess. Empty cup?"], ["say", "luis", "Empty cup. I pushed every button lol"], ["say", "olivia", "We all did lol"]] },
  { h:9.0, who:["erica", "allyson"], s:[["say", "erica", "Is it true? The coffee machine is empty?"], ["say", "allyson", "That's what I heard. Nobody knows how to change it.", 3.2], ["say", "erica", "On a Tuesday morning. Brave machine lol"], ["say", "allyson", "Very brave lol"]] },
  { h:9.2, who:["stephanie", "debbie"], s:[["walk", "stephanie", "coffee", 9, "Trying the coffee machine"], ["arrive", "stephanie"], ["wait", 6], ["back", "stephanie"], ["say", "debbie", "Any luck?"], ["say", "stephanie", "I opened the little door and closed it again.", 3.0], ["say", "debbie", "That's further than anyone else got lol"], ["say", "stephanie", "Progress lol"]] },
  { h:9.4, who:["carla", "olivia", "debbie"], s:[["say", "carla", "Okay, who changed it last time?"], ["say", "olivia", "Nobody remembers. It just always worked.", 3.0], ["say", "debbie", "Maybe it changes itself and today it's tired lol", 3.2], ["say", "carla", "Same, honestly lol"]] },
  { h:9.6, who:["allyson", "erica"], s:[["walk", "allyson", "coffee", 9, "Going for a coffee"], ["arrive", "allyson"], ["wait", 4], ["back", "allyson"], ["say", "erica", "Did you get one?"], ["say", "allyson", "Hot water. Just hot water lol"], ["say", "erica", "Hot water is basically tea, right? lol"], ["say", "allyson", "Not even close lol"]] },
  { h:9.8, who:["luis", "carla"], s:[["say", "luis", "Is there a manual for the coffee machine somewhere?"], ["say", "carla", "Probably in a drawer nobody opens lol"], ["say", "luis", "Classic lol"]] },
  { h:10.0, who:["debbie", "stephanie"], s:[["walk", "debbie", "coffee", 9, "Looking for the coffee cartridges"], ["arrive", "debbie"], ["wait", 6], ["back", "debbie"], ["say", "stephanie", "Well?"], ["say", "debbie", "I found the new cartridges. Now I just need to know where they go.", 3.6], ["say", "stephanie", "Halfway there lol"], ["say", "debbie", "The hard half lol"]] },
  { h:10.2, who:["olivia", "luis"], s:[["say", "olivia", "Luis, you build websites. Can you fix a coffee machine?", 3.2], ["say", "luis", "Different kind of machine lol"], ["say", "olivia", "Worth asking lol"]] },
  { h:10.4, who:["erica", "carla"], s:[["walk", "erica", "coffee", 9, "Checking if the coffee machine fixed itself"], ["arrive", "erica"], ["wait", 4], ["back", "erica"], ["say", "carla", "Still empty?"], ["say", "erica", "Still empty. I thought maybe it fixed itself.", 3.0], ["say", "carla", "We all keep hoping lol"]] },
  { h:10.6, who:["stephanie", "allyson"], s:[["say", "stephanie", "How many people went to the coffee machine this morning?", 3.2], ["say", "allyson", "All of us. At least twice lol"], ["say", "stephanie", "And nobody has a coffee lol"], ["say", "allyson", "Not a single one lol"]] },
  { h:10.8, who:["carla", "olivia"], s:[["walk", "carla", "coffee", 9, "Reading the coffee machine instructions"], ["arrive", "carla"], ["wait", 6], ["back", "carla"], ["say", "olivia", "Carla, what were you doing over there?"], ["say", "carla", "Reading the little drawing on the side. It's not helping lol", 3.4], ["say", "olivia", "The arrows go everywhere lol"]] },
  { h:11.0, who:["debbie", "erica"], s:[["say", "debbie", "Should we call someone about the coffee machine?"], ["say", "erica", "Who do you call for coffee?"], ["say", "debbie", "Good question lol"], ["say", "erica", "Ghostbusters? lol"]] },
  { h:11.2, who:["luis", "stephanie"], s:[["walk", "luis", "coffee", 9, "Trying the coffee machine"], ["arrive", "luis"], ["wait", 4], ["back", "luis"], ["say", "stephanie", "Luis! Did you fix it?"], ["say", "luis", "I looked at it very seriously. It didn't work lol", 3.2], ["say", "stephanie", "Respect for trying lol"]] },
  { h:11.4, who:["olivia", "allyson"], s:[["say", "olivia", "My cup has been empty since eight."], ["say", "allyson", "Mine too. It's on my desk, waiting.", 3.0], ["say", "olivia", "Hopeful little cups lol"], ["say", "allyson", "Very hopeful lol"]] },
  { h:11.6, who:["stephanie", "carla"], s:[["walk", "stephanie", "coffee", 9, "Trying the coffee machine again"], ["arrive", "stephanie"], ["wait", 6], ["back", "stephanie"], ["say", "carla", "Any news from the coffee machine?"], ["say", "stephanie", "Still red. Still beeping. I said please this time lol", 3.4], ["say", "carla", "Manners didn't work either lol"]] },
  { h:11.8, who:["erica", "debbie"], s:[["say", "erica", "I have a meeting in ten and no coffee."], ["say", "debbie", "There's always tea."], ["say", "erica", "Tea doesn't hit the same lol"], ["say", "debbie", "I know lol"]] },
  { h:12.0, who:["allyson", "luis"], s:[["walk", "allyson", "coffee", 9, "Trying to change the coffee cartridge"], ["arrive", "allyson"], ["wait", 5], ["back", "allyson"], ["say", "luis", "Did it work for you?"], ["say", "allyson", "No. I tried the cartridge in three different ways.", 3.2], ["say", "luis", "Three? lol"], ["say", "allyson", "None of them clicked lol"]] },
  { h:12.25, who:["carla", "debbie"], s:[["say", "carla", "I'm getting coffee on my lunch break. Anyone want one?", 3.2], ["say", "debbie", "Yes please! You're a hero."], ["say", "carla", "Taking orders for the whole office lol"]] },
  { h:12.5, who:["olivia", "stephanie"], s:[["walk", "olivia", "coffee", 9, "Going for a coffee"], ["arrive", "olivia"], ["wait", 4], ["back", "olivia"], ["say", "stephanie", "Did the machine change its mind?"], ["say", "olivia", "No. It just looked at me lol"], ["say", "stephanie", "Rude lol"]] },
  { h:12.75, who:["luis", "erica"], s:[["say", "luis", "Has anyone tried turning it off and on again?"], ["say", "erica", "Carla did. Twice."], ["say", "luis", "And?"], ["say", "erica", "It came back on. Still empty lol"]] },
  { h:13.0, who:["debbie", "olivia"], s:[["walk", "debbie", "coffee", 9, "Reading the cartridge box"], ["arrive", "debbie"], ["wait", 6], ["back", "debbie"], ["say", "olivia", "Debbie, I saw you reading the box."], ["say", "debbie", "There's a website on the back. I'll look later.", 3.2], ["say", "olivia", "A real lead lol"]] },
  { h:13.25, who:["stephanie", "allyson", "erica"], s:[["say", "stephanie", "Okay, the coffee machine has beaten all of us today.", 3.2], ["say", "allyson", "It's undefeated lol"], ["say", "erica", "Eight people against one machine lol"], ["say", "stephanie", "And it's winning lol"]] },
  { h:13.5, who:["carla", "luis"], s:[["walk", "carla", "coffee", 9, "Trying the coffee machine"], ["arrive", "carla"], ["wait", 4], ["back", "carla"], ["say", "luis", "Carla, still nothing?"], ["say", "carla", "Still nothing. I brought my mug just in case lol", 3.0], ["say", "luis", "Always prepared lol"]] },
  { h:13.75, who:["olivia", "debbie"], s:[["say", "olivia", "Did you check the website on the box?"], ["say", "debbie", "Not yet. Doing it now, actually."], ["say", "olivia", "The whole office is counting on you lol"], ["say", "debbie", "No pressure lol"]] },
  { h:14.0, who:["erica", "allyson"], s:[["walk", "erica", "coffee", 9, "Going for a coffee"], ["arrive", "erica"], ["wait", 4], ["back", "erica"], ["say", "allyson", "Coffee?"], ["say", "erica", "Hot water again lol"], ["say", "allyson", "We're becoming tea people lol"]] },
  { h:14.25, who:["stephanie", "carla"], s:[["say", "stephanie", "I've walked to that machine five times today."], ["say", "carla", "That's your steps for the day lol"], ["say", "stephanie", "Best workout ever lol"]] },
  { h:14.5, who:["luis", "olivia"], s:[["say", "luis", "Do you think we'll have coffee before four?"], ["say", "olivia", "I've stopped hoping lol"], ["say", "luis", "Me too. Almost lol"]] },
  { h:14.75, who:["debbie", "stephanie"], s:[["say", "debbie", "I think I found it. There's a video on the website!", 3.2], ["say", "stephanie", "A video?! Go, go, go!"], ["say", "debbie", "Okay, watching it now lol"]] },
  { h:15.0, who:["allyson", "carla"], s:[["say", "allyson", "Is it true Debbie found a video?"], ["say", "carla", "That's the rumour. Everyone's watching her.", 3.0], ["say", "allyson", "The coffee hero we needed lol"]] },
  { h:15.25, who:["debbie", "olivia", "stephanie"], miss:function(){ EP.reveal = true; },
    s:[["walk", "debbie", "coffee", 9, "Trying the button from the video"], ["arrive", "debbie"], ["wait", 6], ["do", function(){ EP.reveal = true; }], ["say", "debbie", "IT WORKS! It was one little button at the back!", 3.4], ["back", "debbie"],
       ["say", "olivia", "One button?!"], ["say", "debbie", "One button. All day lol"], ["say", "stephanie", "I opened that door like ten times lol"], ["say", "olivia", "We all did lol"]] },
  { h:15.35, who:["olivia", "stephanie", "carla"], s:[["walk", "olivia", "coffee", 12, "Getting the first coffee of the day"], ["walk", "stephanie", "coffee", 12, "In the coffee line", null, 0.6], ["walk", "carla", "coffee", 12, "In the coffee line", null, 1.2], ["arrive", "olivia"], ["arrive", "stephanie"], ["arrive", "carla"],
       ["say", "carla", "Is this a line? For coffee?"], ["say", "olivia", "Biggest line of the year lol"], ["say", "stephanie", "Worth every second lol"], ["back", "olivia"], ["back", "stephanie"], ["back", "carla"]] },
  { h:15.55, who:["luis", "erica", "allyson"], s:[["walk", "luis", "coffee", 12, "Getting the first coffee of the day"], ["walk", "erica", "coffee", 12, "In the coffee line", null, 0.6], ["walk", "allyson", "coffee", 12, "In the coffee line", null, 1.2], ["arrive", "luis"], ["arrive", "erica"], ["arrive", "allyson"],
       ["say", "erica", "Finally! A real coffee!"], ["say", "allyson", "At three thirty in the afternoon lol"], ["say", "luis", "Better late than never lol"], ["back", "luis"], ["back", "erica"], ["back", "allyson"]] },
  { h:15.8, who:["carla", "debbie"], s:[["say", "carla", "Debbie, you saved the office today."], ["say", "debbie", "It was one button lol"], ["say", "carla", "The most important button lol"]] },
  { h:16.0, who:["olivia", "erica"], s:[["say", "olivia", "Can we put a note on the machine? Push the button at the back.", 3.4], ["say", "erica", "With a big arrow lol"], ["say", "olivia", "And Debbie's name on it lol"]] },
  { h:16.2, who:["stephanie", "luis"], s:[["say", "stephanie", "Third coffee since it got fixed lol"], ["say", "luis", "Making up for the morning?"], ["say", "stephanie", "Exactly lol"]] },
  { h:16.4, who:["allyson", "debbie"], s:[["say", "allyson", "Next time it's empty, we call you first."], ["say", "debbie", "I'll be ready. One button lol"], ["say", "allyson", "One button lol"]] }
];
EP_SCRIPTS.coffee = EP_SCRIPTS.coffee.concat([
  { h:9.1, who:["luis", "debbie"], s:[["say", "luis", "Debbie, do you know anything about coffee machines?"], ["say", "debbie", "Only how to push the button lol"], ["say", "luis", "Same here. And the button isn't working lol", 3.0], ["say", "debbie", "Then we're both experts lol"]] },
  { h:9.7, who:["olivia", "carla"], s:[["say", "olivia", "I brought my good mug today. For nothing lol"], ["say", "carla", "The nice blue one?"], ["say", "olivia", "The nice blue one. Empty lol"], ["say", "carla", "It's still a nice mug lol"]] },
  { h:10.5, who:["allyson", "debbie"], s:[["say", "allyson", "Debbie, is it true you found the new cartridges?", 3.0], ["say", "debbie", "Yes! In the cabinet under the counter."], ["say", "allyson", "So we're close?"], ["say", "debbie", "We have the cartridge. We don't have the instructions lol", 3.4], ["say", "allyson", "Halfway there lol"]] },
  { h:11.1, who:["carla", "erica"], s:[["say", "carla", "I counted. Twelve trips to the coffee machine this morning.", 3.4], ["say", "erica", "Twelve? And no coffee?"], ["say", "carla", "Zero coffee lol"], ["say", "erica", "We should put that on the missions board lol"]] },
  { h:12.6, who:["luis", "allyson"], s:[["say", "luis", "Did Carla really go out for coffee?"], ["say", "allyson", "She did! She's bringing some back."], ["say", "luis", "Carla is the hero of the day."], ["say", "allyson", "Until someone fixes the machine lol"]] },
  { h:13.15, who:["erica", "olivia"], s:[["say", "erica", "Olivia, did you try the hot water trick?"], ["say", "olivia", "What trick?"], ["say", "erica", "Hot water and imagination lol"], ["say", "olivia", "Not working for me lol"]] },
  { h:13.9, who:["luis", "debbie"], s:[["say", "luis", "Debbie, any luck with the website on the box?"], ["say", "debbie", "It's a really slow website lol", 3.0], ["say", "luis", "Want me to look?"], ["say", "debbie", "It's not your website, Luis lol"], ["say", "luis", "True. I can't fix that one lol"]] },
  { h:14.35, who:["olivia", "allyson"], s:[["say", "olivia", "I think I'm going to switch to tea for good.", 3.0], ["say", "allyson", "Don't say that! Coffee will come back."], ["say", "olivia", "Will it though?"], ["say", "allyson", "I believe in Debbie lol"]] },
  { h:14.65, who:["erica", "luis"], s:[["say", "erica", "Luis, can you make a page called how to fix the coffee machine?", 3.4], ["say", "luis", "Sure. What goes on it?"], ["say", "erica", "Nothing yet. Nobody knows lol"], ["say", "luis", "Short page then lol"]] },
  { h:15.45, who:["debbie", "erica"], s:[["say", "erica", "Debbie! I heard you fixed the coffee!"], ["say", "debbie", "One button at the back. That's it.", 3.0], ["say", "erica", "We all walked past it all day lol"], ["say", "debbie", "A hundred times lol"], ["say", "erica", "You deserve the first cup lol"]] },
  { h:16.1, who:["carla", "luis"], s:[["say", "carla", "I bought coffee for everyone at lunch, and then it got fixed lol", 3.4], ["say", "luis", "Two coffees today then."], ["say", "carla", "Double coffee day lol"], ["say", "luis", "Best kind of day lol"]] }
]).sort(function(a, b){ return a.h - b.h; });
/* Dec 10 episode (Luis): the printer is down AGAIN, a week after Sam fixed it. Carla needs the awards
   certificates. Payoff 3:40: Sam clears the queue and it prints last week's 200 brochures again. */
EP_SCRIPTS.printer2 = [
  { h:8.22, who:["debbie", "olivia"], s:[["walk", "debbie", "printer", 8, "Printing the morning report"], ["back", "debbie"], ["say", "olivia", "Got it?"], ["say", "debbie", "The orange light is back lol"], ["say", "olivia", "Oh no. Not again lol"]] },
  { h:8.38, who:["carla", "stephanie"], s:[["say", "carla", "Please tell me the printer works today."], ["say", "stephanie", "Debbie says the orange light is back."], ["say", "carla", "I have the awards certificates to print!", 3.2], ["say", "stephanie", "Of course you do lol"]] },
  { h:8.45, who:["luis", "olivia"], s:[["walk", "luis", "printer", 9, "Checking the printer"], ["back", "luis"], ["say", "olivia", "Well?"], ["say", "luis", "Same blinking as last week. Exactly the same lol", 3.2]] },
  { h:8.6, who:["erica", "allyson"], s:[["say", "erica", "Didn't Sam fix the printer last week?"], ["say", "allyson", "He did. It lasted a week lol"], ["say", "erica", "A whole week. New record lol"]] },
  { h:9.6, who:["carla", "debbie"], s:[["walk", "carla", "printer", 10, "Printing the awards certificates"], ["back", "carla"], ["say", "debbie", "Anything?"], ["say", "carla", "It says warming up. It said that last week too lol", 3.2]] },
  { h:9.8, who:["stephanie", "olivia"], s:[["say", "stephanie", "Déjà vu, right?"], ["say", "olivia", "Same printer, same light, same us lol"], ["say", "stephanie", "Same Thursday feeling lol"]] },
  { h:10.05, who:["olivia", "erica"], s:[["walk", "olivia", "printer", 8, "Waiting for a printout"], ["back", "olivia"], ["say", "erica", "Printout?"], ["say", "olivia", "Printing... in its dreams lol"]] },
  { h:8.75, who:["debbie", "stephanie"], s:[["say", "debbie", "Okay, nobody touch the printer until after the awards.", 3.2], ["say", "stephanie", "Deal. Awards first, printer later lol"]] },
  { h:9.4, who:["stephanie", "debbie"], s:[["say", "stephanie", "What a reveal! Now back to the printer drama lol", 3.2], ["say", "debbie", "Still orange. I checked on the way back lol"]] },
  { h:10.3, who:["stephanie", "carla"], s:[["walk", "stephanie", "printer", 9, "Trying the printer again"], ["back", "stephanie"], ["say", "carla", "Any change?"], ["say", "stephanie", "It blinked faster. Is that good?", 3.0], ["say", "carla", "Nobody knows lol"]] },
  { h:10.7, who:["erica", "allyson"], s:[["walk", "erica", "printer", 4, "Sending a printout on the way to a meeting"], ["arrive", "erica"], ["say", "erica", "I'll get it after my meeting!"], ["back", "erica"], ["say", "allyson", "Brave lol"]] },
  { h:10.9, who:["olivia", "debbie"], s:[["say", "olivia", "I printed a single page at nine."], ["say", "debbie", "Is it out?"], ["say", "olivia", "It's somewhere inside, thinking about it lol", 3.2]] },
  { h:11.1, who:["carla", "olivia"], s:[["walk", "carla", "printer", 12, "Refilling the printer paper", "fixprinter"], ["back", "carla"], ["say", "carla", "Paper in every tray. Now it wants tray 5.", 3.2], ["say", "olivia", "There is no tray 5 lol"], ["say", "carla", "I know lol"]] },
  { h:11.3, who:["luis", "stephanie"], s:[["say", "luis", "Same problem as last week, same day of the week.", 3.0], ["say", "stephanie", "Maybe it hates Thursdays."], ["say", "luis", "Relatable lol"]] },
  { h:11.5, who:["allyson", "carla"], s:[["say", "allyson", "Carla, is the upstairs printer working?"], ["say", "carla", "I asked. They're using ours lol"], ["say", "allyson", "Which doesn't work lol"]] },
  { h:11.7, who:["debbie", "luis"], s:[["walk", "debbie", "printer", 10, "Turning the printer off and on", "fixprinter"], ["back", "debbie"], ["say", "luis", "Off and on?"], ["say", "debbie", "Off, on, and a little talk lol"]] },
  { h:11.9, who:["olivia", "stephanie"], s:[["say", "olivia", "Should we just write the certificates by hand?", 3.0], ["say", "stephanie", "With nice handwriting?"], ["say", "olivia", "Mine is not nice lol"]] },
  { h:12.15, who:["carla", "erica"], s:[["say", "carla", "I'm calling IT again. Same ticket, round two.", 3.2], ["say", "erica", "Tell Sam we missed him lol"]] },
  { h:12.4, who:["olivia", "luis"], s:[["say", "olivia", "Luis, want to try the printer again? Last time you almost had it.", 3.4], ["say", "luis", "Almost is generous lol"], ["walk", "luis", "printer", 11, "Taking another look at the printer", "fixprinter"], ["back", "luis"], ["say", "olivia", "And?"], ["say", "luis", "It blinked at me. Twice lol"]] },
  { h:12.75, who:["stephanie", "debbie"], s:[["say", "stephanie", "How many people walked to the printer today?"], ["say", "debbie", "All of us. Some twice lol"], ["say", "stephanie", "And how many pages came out?"], ["say", "debbie", "Zero lol"]] },
  { h:13.0, who:["carla", "debbie"], s:[["say", "carla", "Sam's coming after lunch. Same as last week.", 3.0], ["say", "debbie", "Same time, same printer lol"], ["say", "carla", "He's going to laugh at us lol"]] },
  { h:13.2, who:["erica", "allyson"], s:[["walk", "erica", "printer", 6, "Checking on a printout"], ["back", "erica"], ["say", "allyson", "Got your agenda?"], ["say", "erica", "From this morning? No lol"]] },
  { h:13.4, who:["olivia", "carla"], s:[["walk", "olivia", "printer", 8, "Looking at the printer screen"], ["back", "olivia"], ["say", "carla", "What does the screen say?"], ["say", "olivia", "Printing job 1 of 214 lol"], ["say", "carla", "214?? lol"]] },
  { h:13.6, who:["carla", "stephanie"], s:[["say", "carla", "Who sent 214 jobs to the printer?"], ["say", "stephanie", "Not me! I sent one!"], ["say", "carla", "Everyone sent one, apparently lol"]] },
  { h:13.8, who:["luis", "debbie"], s:[["say", "luis", "214 jobs. Is someone printing a book?"], ["say", "debbie", "A very long book lol"], ["say", "luis", "Maybe it's a holiday novel lol"]] },
  { h:14.05, who:["carla", "erica"], guest:"itsam", s:[["walk", "itsam", "printer", 30, "Fixing the printer, again", "fixprinter"], ["arrive", "itsam"], ["walk", "carla", "printer", 24, "Watching Sam fix the printer", null, 0.65], ["arrive", "carla"], ["back", "carla"], ["say", "carla", "Sam says hi. And sorry lol"], ["say", "erica", "Sorry for what?"], ["say", "carla", "He'll explain lol"]] },
  { h:14.3, who:["debbie", "olivia"], s:[["say", "debbie", "Is it fixed?"], ["say", "olivia", "Sam says it's clearing the queue."], ["say", "debbie", "All 214? lol"], ["say", "olivia", "All 214 lol"]] },
  { h:14.5, who:["stephanie", "carla"], s:[["walk", "stephanie", "printer", 8, "Checking the printer"], ["back", "stephanie"], ["say", "carla", "Still clearing?"], ["say", "stephanie", "Job 40 of 214. We're getting there lol"]] },
  { h:14.7, who:["luis", "allyson"], s:[["say", "allyson", "Luis, do you know what's in the queue?"], ["say", "luis", "Sam says some of it is from last week.", 3.0], ["say", "allyson", "Last week?? lol"]] },
  { h:14.9, who:["olivia", "debbie"], s:[["say", "olivia", "If last week is in the queue... the brochures?", 3.2], ["say", "debbie", "Oh no. The two hundred brochures? lol"], ["say", "olivia", "Carla is going to love this lol"]] },
  { h:15.1, who:["carla", "stephanie"], s:[["walk", "carla", "printer", 10, "Waiting for the awards certificates"], ["back", "carla"], ["say", "stephanie", "Certificates?"], ["say", "carla", "Not yet. Job 150 lol"]] },
  { h:15.3, who:["erica", "allyson"], s:[["say", "erica", "Should we all stand back from the printer?"], ["say", "allyson", "Safety distance lol"], ["say", "erica", "I'm serious lol"]] },
  { h:15.6, who:["carla", "debbie", "olivia"], miss:function(t){ if (!EP.flood) EP.flood = t; EP.taken = t; },
    s:[["do", function(t){ EP.flood = t; }], ["wait", 4], ["say", "debbie", "Wait... it's printing!"], ["say", "carla", "My certificates!!"],
       ["walk", "carla", "printer", 40, "Picking up the printouts"], ["arrive", "carla"], ["wait", 38], ["do", function(t){ EP.taken = t; BY.carla.carryPaper = true; }], ["back", "carla"],
       ["say", "carla", "Two hundred brochures. From last week. AGAIN lol", 3.4], ["say", "olivia", "And the certificates?"], ["say", "carla", "At the very bottom lol"]] },
  { h:15.85, who:["carla", "olivia"], s:[["do", function(){ BY.carla.carryPaper = true; }], ["walk", "carla", "olivia", 7, "Handing out printouts"], ["arrive", "carla"], ["say", "carla", "Here's yours. From nine this morning lol"], ["say", "olivia", "A classic lol"], ["back", "carla"]] },
  { h:15.95, who:["luis", "stephanie"], s:[["say", "luis", "So we have four hundred brochures now."], ["say", "stephanie", "For one event lol"], ["say", "luis", "Very prepared lol"]] },
  { h:16.2, who:["debbie", "carla"], s:[["say", "debbie", "Same time next Thursday?"], ["say", "carla", "Please no lol"], ["say", "debbie", "I'll warm up the printer lol"]] },
  { h:16.4, who:["erica", "allyson"], s:[["walk", "erica", "printer", 5, "Picking up a printout"], ["arrive", "erica"], ["say", "erica", "My agenda! Seven hours later!"], ["do", function(){ BY.erica.carryPaper = true; }], ["back", "erica"], ["say", "allyson", "Right on time lol"]] }
];
/* Dec 9 episode: Olivia's blue mug (the one from coffee day) goes missing, the whole office searches, it was in the dishwasher */
EP_SCRIPTS.mug = [
  { h:8.2, who:["olivia", "debbie"], s:[["say", "olivia", "Has anyone seen my blue mug? It was right here."], ["say", "debbie", "The nice one from yesterday?"], ["say", "olivia", "That one. Blue, white handle."], ["say", "debbie", "It'll turn up lol"]] },
  { h:8.4, who:["olivia", "allyson"], s:[["walk", "olivia", "coffee", 8, "Looking for her blue mug"], ["arrive", "olivia"], ["wait", 4], ["back", "olivia"], ["say", "allyson", "Found it?"], ["say", "olivia", "Not by the kettle. Not next to the tea bags either lol", 3.4], ["say", "allyson", "Small wins lol"]] },
  { h:8.6, who:["carla", "olivia"], s:[["say", "carla", "Olivia, I'll keep an eye out for your mug."], ["say", "olivia", "Thank you! Blue, white handle."], ["say", "carla", "On it lol"]] },
  { h:8.8, who:["olivia", "luis"], s:[["walk", "olivia", "luis", 7, "Looking for her blue mug"], ["arrive", "olivia"], ["say", "olivia", "Luis, did my blue mug end up on your desk?"], ["say", "luis", "Only my own mugs here. Sorry!"], ["say", "olivia", "Worth a look lol"], ["back", "olivia"]] },
  { h:9.0, who:["erica", "allyson"], s:[["say", "erica", "Why is Olivia checking everyone's desk?"], ["say", "allyson", "Her blue mug is missing."], ["say", "erica", "The famous blue mug lol"], ["say", "allyson", "It's had a big week lol"]] },
  { h:9.2, who:["debbie", "olivia"], s:[["walk", "debbie", "printer", 6, "Checking the printers for Olivia's mug"], ["arrive", "debbie"], ["wait", 3], ["back", "debbie"], ["say", "olivia", "Anything by the printers?"], ["say", "debbie", "Lots of paper. No mug lol"], ["say", "olivia", "Thanks for looking!"]] },
  { h:9.4, who:["debbie", "olivia"], s:[["say", "debbie", "When did you last see it?"], ["say", "olivia", "Yesterday, with my afternoon tea.", 3.2], ["say", "debbie", "So it had a good last day lol"], ["say", "olivia", "Don't say last lol"]] },
  { h:9.6, who:["olivia", "carla"], s:[["walk", "olivia", "coffee", 9, "Checking the kitchen cabinets"], ["arrive", "olivia"], ["wait", 5], ["back", "olivia"], ["say", "carla", "Any luck in the cabinets?"], ["say", "olivia", "So many mugs. None of them mine lol"], ["say", "carla", "Where do all those mugs come from? lol"]] },
  { h:9.8, who:["luis", "carla"], s:[["say", "luis", "Should I put a lost mug banner on the homepage? lol"], ["say", "carla", "Big hero image, blue background lol"], ["say", "luis", "Optimized, of course lol"]] },
  { h:10.0, who:["allyson", "olivia"], s:[["say", "allyson", "Olivia, I have a spare mug if you need one."], ["say", "olivia", "That's so sweet! It's not the same though.", 3.0], ["say", "allyson", "I get it. Mugs are personal lol"]] },
  { h:10.2, who:["carla", "debbie"], s:[["walk", "carla", "coffee", 6, "Looking for Olivia's mug"], ["arrive", "carla"], ["wait", 4], ["back", "carla"], ["say", "debbie", "Carla, are you searching too?"], ["say", "carla", "The whole office is searching now lol"], ["say", "debbie", "Team effort lol"]] },
  { h:10.4, who:["erica", "olivia"], s:[["say", "erica", "Did you check the meeting room? Things end up there.", 3.0], ["say", "olivia", "Good idea! I'll go look."], ["say", "erica", "Half my pens live there lol"]] },
  { h:10.6, who:["olivia", "carla"], s:[["walk", "olivia", "meeting", 9, "Checking the meeting room for her mug"], ["arrive", "olivia"], ["wait", 5], ["back", "olivia"], ["say", "carla", "Meeting room?"], ["say", "olivia", "Three water glasses and a marker. No mug lol", 3.2], ["say", "carla", "Close though lol"]] },
  { h:10.8, who:["debbie", "allyson"], s:[["say", "debbie", "Do you think someone took it by mistake?"], ["say", "allyson", "Maybe. Everyone loves a blue mug lol"], ["say", "debbie", "I'll check my desk, just in case."], ["say", "allyson", "Me too lol"]] },
  { h:11.0, who:["luis", "olivia"], s:[["say", "luis", "Olivia, I checked my desk again. Still only my mugs.", 3.2], ["say", "olivia", "Thank you for checking twice lol"], ["say", "luis", "Anytime lol"]] },
  { h:11.2, who:["allyson", "erica"], s:[["walk", "allyson", "coffee", 6, "Getting a coffee and checking for the mug"], ["arrive", "allyson"], ["wait", 4], ["back", "allyson"], ["say", "erica", "Any sign of the mug?"], ["say", "allyson", "No, but I looked behind the coffee machine.", 3.0], ["say", "erica", "Very thorough lol"]] },
  { h:11.4, who:["carla", "olivia"], s:[["say", "carla", "What if it went home with someone?"], ["say", "olivia", "Then it's having a nice day off lol"], ["say", "carla", "Lucky mug lol"]] },
  { h:11.6, who:["olivia", "debbie"], s:[["say", "olivia", "I'm using a paper cup today. It feels so wrong lol"], ["say", "debbie", "Very temporary lol"], ["say", "olivia", "I hope so lol"]] },
  { h:11.8, who:["erica", "luis"], s:[["walk", "erica", "coffee", 6, "Checking the drying rack"], ["arrive", "erica"], ["wait", 4], ["back", "erica"], ["say", "luis", "Find anything, Erica?"], ["say", "erica", "The drying rack is empty. Just spoons lol"], ["say", "luis", "Spoons are everywhere lol"]] },
  { h:12.0, who:["erica", "allyson"], s:[["say", "erica", "Lunch break mug search, anyone?"], ["say", "allyson", "I'll check the lunch tables!"], ["say", "erica", "Perfect lol"]] },
  { h:12.25, who:["debbie", "carla"], s:[["say", "debbie", "Is there a lost and found in this office?"], ["say", "carla", "There is now. It's my desk lol"], ["say", "debbie", "Anything in it?"], ["say", "carla", "One glove and a phone charger lol"]] },
  { h:12.5, who:["olivia", "allyson"], s:[["say", "olivia", "Nobody found it at lunch either."], ["say", "allyson", "It'll show up when you stop looking. They always do.", 3.2], ["say", "olivia", "Then I'm officially not looking lol"]] },
  { h:12.75, who:["luis", "erica"], s:[["say", "luis", "I heard the mug search is official now."], ["say", "erica", "I even heard about it in my meeting lol"], ["say", "luis", "Big story lol"]] },
  { h:13.0, who:["olivia", "carla"], s:[["walk", "olivia", "coffee", 6, "Getting some water (not looking for her mug)"], ["arrive", "olivia"], ["wait", 4], ["back", "olivia"], ["say", "carla", "Olivia! I thought you stopped looking lol"], ["say", "olivia", "I was just getting water. Mostly lol"], ["say", "carla", "Mostly lol"]] },
  { h:13.25, who:["allyson", "debbie"], s:[["say", "allyson", "Debbie, didn't you find the coffee button yesterday?"], ["say", "debbie", "I did!"], ["say", "allyson", "Maybe you can find the mug too lol"], ["say", "debbie", "I'll do my best lol"]] },
  { h:13.5, who:["erica", "carla"], s:[["say", "erica", "Did anyone check the windowsill?"], ["say", "carla", "Olivia did. Twice lol"], ["say", "erica", "Okay. Just making sure lol"]] },
  { h:13.75, who:["luis", "olivia"], s:[["walk", "luis", "printer", 6, "Picking up a printout"], ["arrive", "luis"], ["wait", 3], ["back", "luis"], ["say", "olivia", "No mug by the printers?"], ["say", "luis", "Only my printout. Sorry!"], ["say", "olivia", "Thanks for looking!"]] },
  { h:14.0, who:["stephanie", "olivia"], s:[["say", "stephanie", "Olivia, I can order you a new one if it doesn't show up.", 3.2], ["say", "olivia", "That's so nice! Let's give it one more day.", 3.0], ["say", "stephanie", "Deal lol"]] },
  { h:14.25, who:["debbie", "luis"], s:[["say", "debbie", "If I were a mug, where would I hide? lol"], ["say", "luis", "Somewhere warm and cozy lol"], ["say", "debbie", "Hmm. Good point."]] },
  { h:14.5, who:["stephanie", "debbie"], s:[["walk", "stephanie", "coffee", 6, "Looking under the counter"], ["arrive", "stephanie"], ["wait", 4], ["back", "stephanie"], ["say", "debbie", "Anything under the counter?"], ["say", "stephanie", "Paper towels and coffee cartridges lol"], ["say", "debbie", "The famous cartridges lol"]] },
  { h:14.75, who:["olivia", "luis"], s:[["say", "olivia", "I've checked every desk, every cabinet and the meeting room.", 3.4], ["say", "luis", "Did you check the dishwasher?"], ["say", "olivia", "Who checks the dishwasher? lol"], ["say", "luis", "Fair lol"]] },
  { h:15.0, who:["debbie", "olivia", "stephanie"], miss:function(){ EP.reveal = true; },
    s:[["walk", "debbie", "coffee", 9, "Emptying the dishwasher"], ["arrive", "debbie"], ["wait", 5], ["do", function(){ EP.reveal = true; }], ["say", "debbie", "Olivia! Is this your mug? It was in the dishwasher!", 3.4], ["back", "debbie"],
       ["say", "olivia", "In the dishwasher?!"], ["say", "debbie", "Clean and shiny lol"], ["say", "olivia", "I put it there yesterday so it'd be clean for today lol", 3.4], ["say", "allyson", "And nobody opened it since lol"]] },
  { h:15.15, who:["olivia", "stephanie"], miss:function(){ EP.taken = 1; },
    s:[["walk", "olivia", "coffee", 8, "Getting her blue mug back"], ["arrive", "olivia"], ["wait", 3], ["do", function(){ EP.taken = 1; }], ["back", "olivia"], ["say", "carla", "Reunited! lol"], ["say", "olivia", "Best moment of my day lol"]] },
  { h:15.35, who:["luis", "stephanie"], s:[["say", "luis", "The mug was in the dishwasher the whole time."], ["say", "stephanie", "The one place nobody looked lol"], ["say", "luis", "Classic lol"]] },
  { h:15.55, who:["stephanie", "debbie"], s:[["say", "stephanie", "Debbie, two days, two mysteries solved."], ["say", "debbie", "The button and the mug lol"], ["say", "stephanie", "What's next? lol"]] },
  { h:15.75, who:["olivia", "stephanie"], s:[["say", "olivia", "First tea in my own mug. It tastes better."], ["say", "stephanie", "It really does lol"]] },
  { h:16.0, who:["stephanie", "olivia"], s:[["say", "stephanie", "Maybe write your name on it?"], ["say", "olivia", "In big letters this time lol"]] },
  { h:16.2, who:["stephanie", "debbie"], s:[["say", "stephanie", "Who runs the dishwasher here, anyway?"], ["say", "debbie", "Apparently nobody lol"], ["say", "stephanie", "New mystery for tomorrow lol"]] },
  { h:16.4, who:["olivia", "debbie"], s:[["say", "olivia", "Thanks everyone for looking today!"], ["say", "debbie", "Anytime. Keep that mug close lol"]] },
  { h:8.5, who:["luis", "debbie"], s:[["say", "luis", "Morning! Coffee machine still working?"], ["say", "debbie", "Working! One button lol"], ["say", "luis", "Best news lol"], ["say", "debbie", "But now Olivia lost her mug lol"]] },
  { h:9.1, who:["carla", "luis"], s:[["say", "carla", "Yesterday the machine, today the mug."], ["say", "luis", "This kitchen is cursed lol"], ["say", "carla", "Tomorrow the spoons lol"]] },
  { h:10.5, who:["allyson", "luis"], s:[["say", "allyson", "Luis, have you seen a blue mug around?"], ["say", "luis", "Everyone's asking me lol"], ["say", "allyson", "You're closest to the kitchen lol"]] },
  { h:11.1, who:["debbie", "erica"], s:[["say", "debbie", "Erica, did you see Olivia's mug in the meeting room?", 3.0], ["say", "erica", "Only pens. My pens lol"], ["say", "debbie", "So that's where they go lol"]] },
  { h:12.6, who:["carla", "luis"], s:[["say", "carla", "Luis, could the mug be in a box somewhere?"], ["say", "luis", "Maybe in the sample box lol"], ["say", "carla", "With the fireplace samples lol"]] },
  { h:13.15, who:["erica", "luis"], s:[["say", "erica", "Luis, any news on Olivia's mug?"], ["say", "luis", "Not yet. The whole office is on it.", 3.0], ["say", "erica", "Best search team in Cambridge lol"]] },
  { h:13.9, who:["debbie", "olivia"], s:[["say", "debbie", "Olivia, describe it one more time."], ["say", "olivia", "Blue, white handle, a tiny chip on the side.", 3.0], ["say", "debbie", "A chip? Now it has character lol"]] },
  { h:14.35, who:["stephanie", "debbie"], s:[["say", "stephanie", "I keep seeing blue mugs everywhere now."], ["say", "debbie", "None of them are hers though lol"], ["say", "stephanie", "None lol"]] },
  { h:15.45, who:["olivia", "stephanie"], s:[["say", "stephanie", "Olivia! I heard you got your mug back!"], ["say", "olivia", "It was in the dishwasher. I put it there lol", 3.0], ["say", "stephanie", "Mystery solved lol"]] }
].sort(function(a, b){ return a.h - b.h; });
var NEWS = [
  { id:"pizza", until:new Date(2026, 10, 24, 18).getTime(),
    drift:["I heard it's pizza AND wings on the 24th!", "Apparently it's pizza, wings and dessert on the 24th.", "Someone said it's a full party on the 24th, pizza, wings, dessert, everything!"], lines:["Did you hear? Pizza on the 24th, from the Halloween win!", "Wait really?? Yay!", "Same week as the Christmas lunch too."] },
  { id:"votes", until:new Date(2026, 10, 30, 18).getTime(),
    drift:["Did you hear the pumpkin won by like twenty votes?", "Apparently the pumpkin won by a crazy amount.", "I heard the pumpkin got almost every single vote lol"], lines:["Did you see the final votes? The pumpkin won by a landslide.", "And the costume missed a tie by ONE vote.", "Robbed lol"] }
];
var KNOWFROM = {};
var KNOW = {};
function knowsNews(p, id){ return (KNOW[id] || []).indexOf(p.id) >= 0; }
function learnNews(p, id){ (KNOW[id] = KNOW[id] || []); if (KNOW[id].indexOf(p.id) < 0) KNOW[id].push(p.id); }
/* screens follow the task in the status */
function goalMode(p){
  if (!p || p.remote || p.guest) return null;
  var g = goalNow(p), L = g ? g.g.label : ""; if (!L) return null;
  if (/fireplace|flame|Optimyst/i.test(L)) return "flame";
  if (/page|site|menu|Convectair|Cadet/i.test(L)) return "cms";
  if (/sell sheet|copy|answer|specs|write/i.test(L)) return "doc";
  if (/dashboard|report|numbers|budget/i.test(L)) return "dash";
  if (/image|photo|banner|design/i.test(L)) return "design";
  if (/booth|event|show/i.test(L)) return "floor";
  if (/ticket/i.test(L)) return "ticket";
  return null;
}
/* rituals: small habits each person keeps (made up, easy to change) */
var RITUALS = [
  { id:"luis", at:"arrive", act:"tidy", dur:5 },
  { id:"stephanie", h:9.1, act:"leanFire", dur:6 },
  { id:"olivia", h:10.2, kind:"coffee" },
  { id:"debbie", h:11.0, kind:"coffee" }, { id:"debbie", h:14.75, kind:"coffee" },
  { id:"carla", h:15.5, kind:"stretch" },
  { id:"erica", h:13.6, kind:"window" },
  { id:"allyson", h:9.0, act:"checklist", dur:12 }
];
var RIT_DONE = {};
/* each person's ritual hours and rituals, looked up often by the director */
var RIT_H = {}, RIT_OF = {};
RITUALS.forEach(function(ri, k){ (RIT_OF[ri.id] = RIT_OF[ri.id] || []).push(k); if (ri.h) (RIT_H[ri.id] = RIT_H[ri.id] || []).push(ri.h); });
/* director: the people side of everyday life (rituals, cups, printers, treats, Plytix, the sample box, plants, the
   Friday call). The drawing side (lamps, props in hands, printer lights) is in renderLife. */
function simLife(t, dt, glob){
  var dk = dayKey();
  dogsWalkWatch();
  for (var pi = 0; pi < PEOPLE.length; pi++) if (STEPS[pi] === t) simLifePerson(PEOPLE[pi], pi, t, dt, dk);
  if (glob) simLifeWorld(t, dt, dk);
}
/* director: everyday life for someone who took a step this second (cup, printing, rituals) */
function simLifePerson(p, i, t, dt, dk){
    if (STEPS[i] !== t || p.guest || p.remote) return;
    var el = t - (p.lifeT === undefined ? t - dt : p.lifeT); p.lifeT = t;
    if (p.lateToday === undefined) p.lateToday = lateToday(p);
    /* frustration fades on its own in about twenty minutes */
    if (p.frus > 0) p.frus = Math.max(0, p.frus - el * 0.0007);
    if (p.carryPaper && p.state === "sit") p.carryPaper = false;
    /* the cup empties sip by sip; empty sends them to the kitchen */
    if (p.cupLevel === undefined) p.cupLevel = rand(0.3, 1);
    if (p.trip && p.trip.kind === "coffee") p.cupLevel = 1;
    if (p.act && p.act.n === "sip" && p.act !== p.lastSip && p.state === "sit") {
      p.lastSip = p.act; p.cupLevel -= rand(0.15, 0.3);
      if (p.cupLevel <= 0.05) { p.needs.coffee = Math.max(p.needs.coffee, 0.95); if (R() < 0.3) sayLater(p, choose(["Empty already?", "Out of " + drinkOf(p) + ". Refill time.", "Who drank my " + drinkOf(p) + "? Oh right, me."]), t + 3.2, 2.4); }
    }
    p.printNeed = Math.min(1.2, (p.printNeed || 0) + el * 0.00011);
    /* rituals */
    var mine = RIT_OF[p.id];
    if (p.state === "sit" && mine) mine.forEach(function(k){
      var ri = RITUALS[k];
      var h0 = ri.at === "arrive" ? arriveH(p) + 0.03 : ri.h;
      if (DAY.h < h0 || DAY.h > h0 + 0.5) return;
      var key = k + ":" + dk; if (RIT_DONE[key] || !idleAtDesk(p)) return;
      RIT_DONE[key] = true;
      if (ri.act) startAct(p, ri.act, t, ri.dur);
      else if (ri.kind === "coffee" && !PEOPLE.some(function(q){ return q.trip && q.trip.kind === "coffee"; })) goTrip(p, t, "coffee", null, aislePath(p.seat, p.side, COFFEE_SPOT, 0));
      else if (ri.kind === "stretch") lifeStretch(p, t);
      else if (ri.kind === "window") lifeWindow(p, t);
    });
}
/* director: the office-wide part of everyday life */
function simLifeWorld(t, dt, dk){
  carryTick(t, dk);
  gameTick(t, dk);
  drillTick(t);
  selfieTick(t, dk);
  raceTick(t, dk);
  planeTick(t, dk);
  flyTick(t, dk);
  itfixTick(t, dk);
  hoopTick(t, dk);
  tossTick(t, dk);
  ev5Tick(t, dk);
  epTick(t, dk);
  var present = presentAt(t);
  LIFE.printers.forEach(function(pr){ if (pr.job && t - pr.job.t0 > 120) pr.job = null; });
  /* Friday team call: someone talks now and then, the purple frame follows whoever speaks */
  var inCall = present.filter(function(q){ return q.act && q.act.n === "vcall"; });
  if (teamCallNow() && inCall.length) {
    if (!TEAMCALL.on) { TEAMCALL.on = true; TEAMCALL.next = t + 3; TEAMCALL.said = {}; }
    if (t > TEAMCALL.next) {
      TEAMCALL.next = t + rand(14, 26);
      var sp = choose(inCall), endSoon = !TEAMCALL_FORCE && DAY.h > 11.45, lines;
      if (!TEAMCALL.said.hi) { TEAMCALL.said.hi = 1; lines = ["Morning everyone! Can you all hear me?", "Hi all! Let's give it a minute for everyone to join."]; }
      else if (endSoon && !TEAMCALL.said.bye) { TEAMCALL.said.bye = 1; lines = ["Okay, that's it from me. Have a great weekend everyone!", "Thanks all! Enjoy the weekend!"]; }
      else lines = ["You're on mute!", "Can everyone see my screen?", "Quick update from my side.", "Sorry, go ahead.", "Sorry, my internet froze for a sec.", "Yes, that's on track for next week.", "I'll send the link after the call.", "Can you go back one slide?", "Agreed, let's do that.", "Any questions before we move on?", "I'll take that one.", "Nothing from me this week!"];
      TEAMCALL.speaker = sp; sayLater(sp, choose(lines), t, 3.4);
    }
  } else if (TEAMCALL.on) { TEAMCALL.on = false; TEAMCALL.speaker = null; }
  /* Plytix goes down for everyone, now and then */
  if (!PLYTIX.next) PLYTIX.next = t + (Q_PLYTIX ? 6 : rand(1500, 5400));
  if (!PLYTIX.on && t > PLYTIX.next && present.length >= 3 && !DAY.closed && !teamCallNow() && DAY.h > 8.5 && DAY.h < 16.5) {
    PLYTIX.on = true; PLYTIX.until = t + rand(60, 120); PLYTIX.next = t + rand(7200, 14400);
    var who = shuffle(present.filter(function(q){ return PLYTIX_TEAM[q.id] && !q.walker && !q.act && !q.chatWith; }));
    if (who[0]) { sayLater(who[0], choose(["Is Plytix down for you too?", "Uh, is Plytix loading for anyone?", "Plytix just died on me. Anyone else?"]), t + 2, 3); startAct(who[0], "facepalm", t + 1, 3); }
    if (who[1]) sayLater(who[1], choose(["Yep, down for me too.", "Same here lol", "Not again..."]), t + 5.5, 2.6);
    if (who[2]) { sayLater(who[2], choose(["Mine too. Coffee break?", "Down. Great timing.", "I was SO close to finishing."]), t + 8.5, 2.6); startAct(who[2], "facepalm", t + 8, 2.5); }
    present.forEach(function(q){ q.typeOn = false; q.mouseOn = false; });
  }
  if (PLYTIX.on) {
    present.forEach(function(q){ if (PLYTIX_TEAM[q.id]) { q.typeOn = false; q.typeNext = t + 2; } });
    if (t > PLYTIX.until) {
      PLYTIX.on = false; PLYTIX.lastAt = t;
      var bk = present.filter(function(q){ return PLYTIX_TEAM[q.id] && !q.chatWith; });
      if (bk[0]) { sayLater(bk[0], choose(["It's back!!", "Plytix is back, everyone!", "Okay we're back. Phew."]), t + 0.5, 2.6); startAct(bk[0], "fist", t + 0.4, 2); }
      if (bk[1] && R() < 0.7) sayLater(bk[1], choose(["Finally!", "Woohoo!", "Back to it."]), t + 3.2, 2.2);
    }
  }
  /* treats: some days someone brings cookies and leaves them on the counter */
  if (TREATS.day !== dk) { TREATS.day = dk; TREATS.on = false; TREATS.at = R() < 0.3 || /[?&]treats=1/.test(location.search) ? (/[?&]treats=1/.test(location.search) ? DAY.h : rand(9.5, 15)) : 99; PEOPLE.forEach(function(q){ q.hadTreat = false; }); }
  if (!TREATS.on && !teamCallNow() && DAY.h >= TREATS.at && DAY.h < TREATS.at + 0.2 && present.length >= 2) {
    var tb = choose(present); TREATS.on = true; TREATS.until = DAY.h + 2; tb.hadTreat = true;
    LIFE.tray.visible = true;
    sayLater(tb, choose(["I brought cookies! They're on the counter by the printers.", "Cookies by the printers, help yourselves!", "Treats on the counter, go go go!"]), t + 1, 3.4);
  }
  if (TREATS.on && (DAY.h > TREATS.until || homeNow(PEOPLE[0]) && DAY.h > 16.9)) { TREATS.on = false; TREATS.at = 99; }
  /* a box arrives: a new product sample, and the team gathers round */
  if (BOXEV.day !== dk) { BOXEV.day = dk; BOXEV.at = /[?&]box=1/.test(location.search) ? DAY.h + 0.003 : (dayRand({ id:"box" }, 3) < 0.25 ? 9.5 + 6 * dayRand({ id:"box" }, 4) : 99); BOXEV.done = false; }
  if (!BOXEV.done && !BOXEV.on && !teamCallNow() && DAY.h >= BOXEV.at && DAY.h < BOXEV.at + 0.5) {
    var own = [BY.stephanie, BY.debbie].filter(idleAtDesk);
    if (own.length) {
      BOXEV.on = true; BOXEV.done = true; BOXEV.t0 = t; LIFE.box.g.visible = true; LIFE.box.f1.rotation.x = 0; LIFE.box.f2.rotation.x = 0;
      var ow = own[0], C0 = LIFE.box.g.position;
      sayLater(ow, choose(["The new sample is here!", "Ooh, the box with the new unit came!", "Delivery! Come see the new one."]), t + 0.5, 3);
      goSpot(ow, t + 0.1, new V3(C0.x, 0, C0.z - 0.55), C0, 58, "Opening the new sample box", null, function(q, t2){ BOXEV.open = t2 + 2; sayLater(q, choose(["Okay, let's see it.", "Moment of truth..."]), t2 + 1, 2.4);
        /* 3 Dec (Luis): at least a minute. The owner walks everyone through it */
        sayLater(q, choose(["This is the new finish everyone asked about.", "Okay, so this is the new model.", "Fresh from the factory!"]), t2 + 14, 2.8);
        sayLater(q, choose(["Look at the flame effect on this one.", "Feel the edge, it's so smooth.", "The remote is in here somewhere..."]), t2 + 24, 2.8);
        sayLater(q, choose(["Photos for the website this week, Olivia?", "We need this on the PDP asap.", "Dealers are going to love it."]), t2 + 34, 2.8);
        sayLater(q, choose(["Okay, careful, it goes to the showroom.", "Alright, let's close it up.", "Back in the box before someone drops it lol"]), t2 + 48, 2.8); }, function(){ BOXEV.on = false; LIFE.box.g.visible = false; BOXEV.open = 0; });
      var spots = [new V3(C0.x - 0.62, 0, C0.z + 0.1), new V3(C0.x + 0.05, 0, C0.z + 0.6), new V3(C0.x + 0.62, 0, C0.z + 0.15)];
      var fans = shuffle(PEOPLE.filter(function(q){ return q !== ow && idleAtDesk(q) && !luisDeepWork(q); })).slice(0, 3);
      fans.forEach(function(q, k){
        q.decideAt = t + 80;
        goSpot(q, t + 2 + k * 2, spots[k], C0, rand(44, 50), "Checking out the new sample", null, function(q2, t2){
          sayLater(q2, choose(["Ooh, the finish looks great.", "It's heavier than I thought.", "Can we keep it here? lol", "Okay that's nice.", "I need one for my living room."]), t2 + 4 + k * 3.5, 2.6);
          sayLater(q2, choose(["How much is this one?", "Does it come in black?", "When does it launch?", "Is that the new remote?"]), t2 + 17 + k * 3.2, 2.6);
          sayLater(q2, choose(["Employee discount, right? lol", "My family would love this.", "Okay, I'm convinced.", "This one's going to sell."]), t2 + 30 + k * 3.4, 2.6);
        });
      });
    }
  }
  /* Fridays: the plants get watered */
  var waterer = BY.carla;
  if (DAY.fri && waterer && DAY.h > 10 && DAY.h < 11.5 && RIT_DONE["water" + dk] === undefined && idleAtDesk(waterer)) {
    RIT_DONE["water" + dk] = 1;
    goSpot(waterer, t, new V3(1.95, 0, 5.75), new V3(2.45, 0, 5.8), 9, "Watering the plants", "water", null, function(q){ RIT_DONE["water" + dk] = 2; });
  }
  /* cold mornings: someone borrows Stephanie's desk fireplace for a minute */
  var S = BY.stephanie, cold = Q_COLD || (DAY.h < 10.5 && simWx(t).temp !== null && simWx(t).temp <= 0);
  if (cold && S && DAY.h < 10.5 && !RIT_DONE["fire" + dk] && S.state === "sit" && visAt(S, t)) {
    var vis = [BY.carla, BY.allyson].filter(function(q){ return q && idleAtDesk(q); });
    if (vis.length && R() < dt * 0.02) {
      RIT_DONE["fire" + dk] = true; var vq = vis[0];
      goSpot(vq, t, new V3(0.95, 0, S.seat.z + 0.5), new V3(2.2, 0.9, S.seat.z + 0.3), 16, "Warming up by Stephanie's fireplace", "warmhands", function(q, t2){
        sayLater(q, "Can I borrow your fireplace for a sec? It's freezing!", t2 + 0.6, 3);
        sayLater(S, choose(["Ha, go ahead!", "That's what it's for!", "Best seat in the house."]), t2 + 4, 2.6);
      });
    }
  }
  simDogs(t);
}
/* who is at their desk right now (worked out only when something needs it) */
function presentAt(t){
  var need = teamCallNow() || TEAMCALL.on || PLYTIX.on || (!PLYTIX.on && t > PLYTIX.next) || (!TREATS.on && DAY.h >= TREATS.at && DAY.h < TREATS.at + 0.2) || TREATS.day !== dayKey();
  return need ? PEOPLE.filter(function(q){ return !q.guest && !q.remote && q.state === "sit" && visAt(q, t); }) : [];
}
/* drawing side of everyday life */
function renderLife(t, dt){
  carryDraw(t);
  drillDraw(t);
  goatPlace();
  planeDraw(t);
  flyDraw(t);
  hoopDraw(t);
  tossDraw(t);
  treeDraw(t);
  var dk = dayKey(), present = PEOPLE.filter(function(q){ return !q.guest && !q.remote && q.state === "sit" && q.root.visible; });
  /* the sun moves across the sky with the real hour */
  var sh = clamp((DAY.h - 7) / 11, 0, 1);
  sun.position.set(lerp(16, -8, sh), 18 + 4 * Math.sin(sh * Math.PI), lerp(12, 17, sh));
  /* dusk: desk lamps come on (earlier in winter) */
  var mo = (DAY.d || worldDate()).getMonth(), dusk = [16.9, 17.5, 18.9, 19.6, 20.3, 20.7, 20.7, 20.2, 19.3, 18.3, 16.9, 16.6][mo] - 0.6;
  var wxK = simWx(t).kind, wxDark = wxK === "rain" || wxK === "snow";
  PEOPLE.forEach(function(p){
    if (p.guest || p.remote) return;
    var here = !(p.state === "away" && p.trip && p.trip.kind === "home"), carrying = p.trip && p.trip.kind === "home" && p.state !== "away";
    if (p.lamp) {
      var want = here && p.state === "sit" && (DAY.h > dusk || darkTarget() > 0.3 || (wxDark && DAY.h > dusk - 1.5)) && p.idx % 2 === 0;
      if (want !== p.lamp.on) { p.lamp.on = want; p.lamp.shade.material = want ? p.lamp.mOn : p.lamp.mOff; }
      p.lamp.pool.material.opacity = lerp(p.lamp.pool.material.opacity, want ? 0.16 : 0, 1 - Math.exp(-dt * 4));
      p.lamp.pool.visible = p.lamp.pool.material.opacity > 0.005;
    }
    /* jacket on the chair and the bag under the desk while they are in; carried in and out */
    if (p.jacket) p.jacket.visible = here && !carrying;
    if (p.bagDesk) p.bagDesk.visible = here && !carrying;
    var b = p.rig && p.rig.b;
    if (p.carryBag) { p.carryBag.visible = !!carrying && p.root.visible && p.id !== "luis"; if (p.carryBag.visible) { b.RightHand.getWorldPosition(p.carryBag.position); p.carryBag.position.y -= 0.14; p.carryBag.rotation.y = p.heading + Math.PI / 2; } }
    if (p.umbrella) { p.umbrella.visible = !!carrying && p.root.visible && wxK === "rain"; if (p.umbrella.visible) { b.LeftHand.getWorldPosition(p.umbrella.position); } }
    /* clutter builds up, gone after the evening tidy */
    if (p.clutter) {
      var tidied = p.tidyDay === dk && (!p.act || p.act.n !== "tidy" || t - p.act.t0 > 2.5);
      /* only Carla keeps paper on her desk: her catalogues, there all day */
      p.clutter.papers[0].visible = p.id === "carla" && here;
      p.clutter.papers[1].visible = p.id === "carla" && here;
      p.clutter.cup.visible = DAY.h > 14.5 && !tidied && here && p.id !== "debbie";
    }
    /* printout in hand on the way back */
    if (p.carryPaper && p.state !== "sit") { if (b) { b.RightHand.getWorldPosition(LIFE.sheet.position); LIFE.sheet.position.y -= 0.04; LIFE.sheet.rotation.set(1.2, p.heading, 0); LIFE.sheet.visible = true; } }
    /* the stack of brochures from the printer payoff: thick, carried flat */
    if (p.id === "carla") { var stk = p.carryPaper && epIsPrinter() && EP.taken && WT() - EP.taken < 120; LIFE.sheet.scale.y = stk ? 22 : 1; if (stk && p.state !== "sit") LIFE.sheet.rotation.set(0, p.heading, 0); }
    /* the cup goes back down after a sip, a little off from where it was */
    if (p.act && p.act.n === "sip" && p.state === "sit") p.lastSipR = p.act;
    if (p.lastSipR && p.act !== p.lastSipR && p.cup && p.cupBase && !(MISHAP.cur && MISHAP.cur.cup === p.cup)) { var cs = (p.lastSipR.t0 * 7.13 + p.idx) % 1; p.lastSipR = null; p.cup.position.set(p.cupBase.x - 0.06 + 0.12 * cs, p.cupBase.y, p.cupBase.z - 0.05 + 0.09 * ((cs * 3.7) % 1)); }
  });
  if (!LIFE.sheet.visible || !PEOPLE.some(function(q){ return q.carryPaper; })) LIFE.sheet.visible = PEOPLE.some(function(q){ return q.carryPaper && q.state !== "sit"; });
  /* printers: the sheet slides out, the light blinks; red while jammed */
  LIFE.printers.forEach(function(pr){
    var j = pr.job;
    if (!j) { pr.led.material.color.setHex(0x29c46b); pr.sheet.visible = false; return; }
    var u = t - j.t0;
    pr.led.material.color.setHex(j.jam && u > 3 ? (Math.sin(t * 8) > 0 ? 0xff3b30 : 0x551111) : (Math.sin(t * 10) > 0 ? 0x29c46b : 0x0d3d20));
    pr.sheet.visible = !j.jam && u > 2;
    if (pr.sheet.visible) pr.sheet.position.z = -0.12 - 0.16 * clamp((u - 2) / 3, 0, 1);
  });
  epDraw(t);
  LIFE.tray.visible = TREATS.on && EP.id !== "cake";
  LIFE.box.g.visible = !!BOXEV.on;
  if (!BOXEV.open) { LIFE.box.f1.rotation.x = 0; LIFE.box.f2.rotation.x = 0; }
  else { var bo = clamp((t - BOXEV.open) / 1.6, 0, 1); LIFE.box.f1.rotation.x = 2.2 * ease(bo); LIFE.box.f2.rotation.x = -2.2 * ease(bo); }
  var waterer = BY.carla;
  if (waterer && waterer.trip && waterer.trip.label === "Watering the plants" && waterer.state === "stay" && waterer.rig.b) { waterer.rig.b.RightHand.getWorldPosition(LIFE.can.position); LIFE.can.position.y -= 0.06; LIFE.can.rotation.y = waterer.heading; LIFE.can.visible = true; } else LIFE.can.visible = false;
  ghostTick(t, present);
  renderCat(t, dt);
  dogsTick(t, dt);
  ambientTick(t, dt, present);
}
/* handles for the QA probe */
window.__life = { LIFE:LIFE, TREATS:TREATS, PLYTIX:PLYTIX, BOXEV:BOXEV, print:lifePrint, window:lifeWindow, phone:lifePhoneWalk, stretch:lifeStretch, treat:lifeTreat };
/* ---------- optional office sound (off until the viewer turns it on) ---------- */
/* sound is on by default (?sound=off turns it off); browsers only let it start after the first click or key press.
   Background: a recorded office murmur, kept low, louder the more people are in, silent when the office is empty */
var AMB = { on:!/[?&]sound=off/.test(location.search || ""), ctx:null, clickAcc:0, bg:null, bgVol:0 };
function ambientBg(){
  if (AMB.bg) return AMB.bg;
  var a = new Audio("audio/office-murmur.mp3"); a.loop = true; a.volume = 0; a.preload = "auto"; AMB.bg = a; return a;
}
function ambientUnlock(e){
  /* a first click on the Sound button itself is handled by the button */
  if (e && e.target && e.target.closest && e.target.closest("#sound")) return;
  ["pointerdown", "keydown", "touchstart"].forEach(function(ev){ window.removeEventListener(ev, ambientUnlock, true); });
  ambientCtx();
  if (!AMB.on) return;
  var p = ambientBg().play(); if (p && p.catch) p.catch(function(){});
}
["pointerdown", "keydown", "touchstart"].forEach(function(ev){ window.addEventListener(ev, ambientUnlock, true); });
function ambientCtx(){
  if (AMB.actx) return AMB.actx;
  try { AMB.actx = new (window.AudioContext || window.webkitAudioContext)(); } catch (e) { AMB.actx = null; }
  return AMB.actx;
}
/* the fire alarm: the classic three beeps, then a pause, while the alarm light flashes */
function drillAlarm(on, t, D){
  var C = AMB.actx;
  if (!C) return;
  if (!on || !AMB.on || document.hidden) { if (AMB.alarm) AMB.alarm.g.gain.setTargetAtTime(0, C.currentTime, 0.02); return; }
  if (C.state === "suspended") C.resume();
  if (!AMB.alarm) {
    var o = C.createOscillator(); o.type = "square"; o.frequency.value = 900;
    var f = C.createBiquadFilter(); f.type = "lowpass"; f.frequency.value = 2400;
    var g = C.createGain(); g.gain.value = 0; o.connect(f); f.connect(g); g.connect(C.destination); o.start();
    AMB.alarm = { o:o, g:g };
  }
  var ph = (t - D.t0) % 4, beep = ph < 3 && (ph % 1) < 0.5;
  AMB.alarm.g.gain.setTargetAtTime(beep ? 0.07 : 0, C.currentTime, 0.01);
}
function ambientStart(){
  if (AMB.ctx) return;
  var C = new (window.AudioContext || window.webkitAudioContext)(); AMB.ctx = C;
  var len = C.sampleRate * 2, buf = C.createBuffer(1, len, C.sampleRate), d = buf.getChannelData(0), last = 0;
  for (var i = 0; i < len; i++) { var w = R() * 2 - 1; last = (last + 0.02 * w) / 1.02; d[i] = last * 3.5; }
  AMB.noise = buf;
  AMB.master = C.createGain(); AMB.master.gain.value = 0; AMB.master.connect(C.destination);
  var room = C.createBufferSource(); room.buffer = buf; room.loop = true;
  var rf = C.createBiquadFilter(); rf.type = "lowpass"; rf.frequency.value = 400;
  var rg = C.createGain(); rg.gain.value = 0.12; room.connect(rf); rf.connect(rg); rg.connect(AMB.master); room.start();
  var mur = C.createBufferSource(); mur.buffer = buf; mur.loop = true;
  var mf = C.createBiquadFilter(); mf.type = "bandpass"; mf.frequency.value = 700; mf.Q.value = 1.2;
  AMB.murG = C.createGain(); AMB.murG.gain.value = 0; mur.connect(mf); mf.connect(AMB.murG); AMB.murG.connect(AMB.master); mur.start();
  var white = C.createBuffer(1, C.sampleRate * 0.03, C.sampleRate), wd = white.getChannelData(0);
  for (i = 0; i < wd.length; i++) wd[i] = (R() * 2 - 1) * Math.pow(1 - i / wd.length, 6);
  AMB.click = white;
}
function ambientTick(t, dt, present){
  if (AMB.bg) {
    var want = AMB.on && !document.hidden && present.length ? 0.16 + 0.2 * Math.min(1, present.length / 6) : 0;
    AMB.bgVol += (want - AMB.bgVol) * (1 - Math.exp(-dt * 0.8));
    AMB.bg.volume = clamp(AMB.bgVol, 0, 1);
    if (AMB.on && AMB.bg.paused && want > 0 && AMB.bg.dataset.played) { var pp = AMB.bg.play(); if (pp && pp.catch) pp.catch(function(){}); }
    if (!AMB.bg.paused) AMB.bg.dataset.played = "1";
  }
  if (!AMB.ctx) return;
  var C = AMB.ctx, on = AMB.on && !document.hidden;
  AMB.master.gain.setTargetAtTime(on ? 0.3 : 0, C.currentTime, 0.3);
  if (!on) return;
  var talking = chats.filter(function(c){ return c.bubbles; }).length;
  AMB.murG.gain.setTargetAtTime(talking ? 0.35 : 0.04, C.currentTime, 0.4);
  var typing = present.filter(function(q){ return q.typeOn && !q.act; }).length;
  AMB.clickAcc += dt * typing * 5.5;
  while (AMB.clickAcc > 1) {
    AMB.clickAcc -= 1;
    var s = C.createBufferSource(); s.buffer = AMB.click; s.playbackRate.value = rand(0.8, 1.4);
    var f = C.createBiquadFilter(); f.type = "highpass"; f.frequency.value = 1800;
    var g = C.createGain(); g.gain.value = rand(0.05, 0.16);
    s.connect(f); f.connect(g); g.connect(AMB.master); s.start(C.currentTime + R() * 0.05);
  }
}

/* ---------- visitors: one at a time, Nolan and Elena come by the most ---------- */
var GUESTS = { next:0, cur:null };
function guestTick(t){
  if (GUESTS.cur) return;
  var gWant = Q_GUEST;
  if (!GUESTS.next) GUESTS.next = t + (gWant ? 3 : rand(60, 120));
  if (t < GUESTS.next) return;
  GUESTS.next = t + rand(30, 60);
  if (DAY.h < 8.5 || DAY.h > 16.6 || teamCallNow()) return;
  function okHost(q){ return !q.guest && available(q) && !q.visitor && !lunchNow(q); }
  var pool = PEOPLE.filter(function(g){ return g.guest && g.freq > 0 && g.state === "gone" && (!gWant || gWant === "now" || g.id === gWant || GUESTS.wantDone) && PEOPLE.some(function(q){ return okHost(q) && (!g.hosts || g.hosts.indexOf(q.id) >= 0); }); });
  if (!pool.length) return;
  var tot = 0; pool.forEach(function(g){ tot += g.freq; });
  var r = R() * tot, g = pool[0];
  for (var i = 0; i < pool.length; i++) { r -= pool[i].freq; if (r <= 0) { g = pool[i]; break; } }
  var hosts = PEOPLE.filter(function(q){ return okHost(q) && (!g.hosts || g.hosts.indexOf(q.id) >= 0); });
  var q = choose(hosts), spot = new V3(q.side * 0.95, 0, q.seat.z + rand(-0.12, 0.12));
  q.visitor = g;
  g.trip = { kind:"visit", target:q, back:false };
  g.act = null;
  planWalk(g, g.trip, aislePath(EXIT_SPOT, 0, spot, 0), t);
  setState(g, "walk", t, g.trip.ts - t + g.trip.w.D);
  logEvent("guest", g, t);
  GUESTS.cur = g; GUESTS.wantDone = true;
}

/* ---------- the director's step for one person ----------
   Runs at every world tick (SIM.DT). Reads only world state, never the drawing. */
function simAgent(p, t, dt){
  if (t < NAPS[p.idx]) return;
  if (p.guest && p.state === "gone") { p.statusNow = "Not on the floor right now"; NAPS[p.idx] = Infinity; return; }
  /* seated with nothing due: skip this step (NAPS[p.idx] is the next moment something can happen; anything that
     involves them from outside, an act, a chat, a visitor leaving, wakes them up) */
  var n = p.needs, w = p.w, el = t - (p.lastT === undefined ? t - dt : p.lastT);
  p.lastT = t; STEPS[p.idx] = t; SIM.full++;
  n.energy = clamp(n.energy - el * 0.004 * (p.typeOn ? 1.3 : 0.6) * DAY.load, 0, 1);
  n.coffee = clamp(n.coffee + el * 0.0019 * w.coffee * DAY.coffee, 0, 1);
  n.social = clamp(n.social + el * 0.0032 * w.social, 0, 1);
  n.focus = clamp(n.focus + el * (p.typeOn ? 0.01 : -0.006), 0, 1);
  if (p.act && t - p.act.t0 > p.act.dur + 0.5) p.act = null;
  if (p.answering && t > p.answering) p.answering = 0;
  p.mood.v += (moodTarget(p) - p.mood.v) * Math.min(1, el * 0.01);
  moodDrift(p, t);
  recomputeMood(p);
  /* walking speed is fixed for a whole leg (set when it starts) */
  if (p.state !== "walk" && p.state !== "up") p.pace = paceOf(p);
  /* states that end at a known time: up, walk, down, stay, visit, coffee, a meeting */
  for (var guard = 0; guard < 6 && p.dur > 0 && p.t0 + p.dur <= t; guard++) simEnd(p, p.t0 + p.dur, t);

  var st = p.state, tr = p.trip;
  if (p.guest && st === "gone") { p.statusNow = "Not on the floor right now"; return; }
  if (st === "sit") {
    var rl = rollAt(p, t);
    if (p.rollEnd && t > p.rollEnd) { p.rollEnd = 0; rollStop(p, t); }
    if (rl > 0.01) { p.typeOn = false; p.typeNext = t + 1; p.decideAt = Math.max(p.decideAt, t + 2); }
    var ln = lunchNow(p);
    if (homeNow(p) && !p.chatWith && !p.answering && !p.visitor && !(rl > 0.01) && p.tidyDay !== dayKey() && !DAY.closed && !wfhToday(p) && DAY.h > 12) {
      p.tidyDay = dayKey(); p.typeOn = false; p.mouseOn = false; startAct(p, "tidy", t, 4.5);
    } else if (homeNow(p) && !p.chatWith && !p.answering && !p.visitor && !(rl > 0.01) && !(p.act && p.act.n === "tidy")) {
      /* time to go: say goodbye to whoever is near, then walk out */
      var bye = DAY.fri ? "See you next week!" : "See you tomorrow!";
      sayLater(p, choose([bye, "Okay, I'm out. " + bye, "Bye everyone! " + bye]), t, 3.6);
      var nb = nearestSitter(p.seat.x, p.seat.z, p);
      if (nb && !homeNow(nb)) sayLater(nb, DAY.fri ? choose(["Have a great weekend!", "Enjoy the weekend!"]) : choose(["See you tomorrow!", "Bye! Have a good night."]), t + 2.4, 3.4);
      p.act = null; p.pendingCoffee = 0;
      goTrip(p, t, "home", null, aislePath(p.seat, p.side, EXIT_SPOT, 0));
    } else if (teamCallNow() && !p.guest) {
      p.typeOn = false; p.mouseOn = false; p.pendingCoffee = 0; p.decideAt = Math.max(p.decideAt, t + 5);
      if (!p.chatWith && !p.answering && !(p.act && p.act.n === "vcall")) { startAct(p, "vcall", t, TEAMCALL_FORCE ? 1800 : Math.max(5, (11.5 - DAY.h) * 3600)); p.act.plan = true; }
    } else if (ln === "out" && !p.chatWith && !p.answering && !p.visitor) {
      p.act = null; p.pendingCoffee = 0;
      goTrip(p, t, "lunch", null, aislePath(p.seat, p.side, EXIT_SPOT, 0));
    } else if (ln === "desk") {
      p.typeOn = false; p.decideAt = Math.max(p.decideAt, t + 4);
      if (!p.act && !p.chatWith && !p.answering) { var lr = R(); if (lr < 0.8) startAct(p, "eat", t, rand(50, 110)); else startAct(p, lr < 0.92 ? "phone" : "sip", t, rand(5, 9)); }
    } else if (p.pendingCoffee && t >= p.pendingCoffee) {
      p.pendingCoffee = 0;
      var buddy = p.coffeeWith; p.coffeeWith = null;
      if (!p.chatWith && (buddy || !PEOPLE.some(function(q){ return q.trip && q.trip.kind === "coffee"; }))) { p.act = null; goTrip(p, t, "coffee", null, aislePath(p.seat, p.side, COFFEE_SPOT, 0)); }
    } else if (p.cal && t >= p.cal.next && !p.act && !p.chatWith && !p.answering && !(wfhUntil(p) && DAY.h < wfhUntil(p) + 0.75)) {
      if (bossAway(p) && R() < 0.85) p.cal.next = t + rand(10, 25);
      else goTrip(p, t, "meeting", null, aislePath(p.seat, p.side, EXIT_SPOT, 0));
    } else if (!p.guest && planOf(p).call && !p.plan.call.done && DAY.h >= p.plan.call.at && !p.act && !p.chatWith && !p.visitor && !p.answering) {
      var pc = p.plan.call; pc.done = true;
      if (DAY.h - pc.at < 0.2) { p.typeOn = false; p.mouseOn = false; startAct(p, "call", t, pc.dur); p.act.plan = true; p.decideAt = t + pc.dur + 2; }
    } else if (t >= p.decideAt && !p.act && !p.chatWith && !p.visitor && !p.answering) {
      /* a decision every 16 to 32 seconds, sooner while nobody is talking (10 Dec: livelier office) */
      p.decideAt = t + (t > CHATQ.end + CHATQ.gap ? rand(7, 14) : rand(16, 32));
      decide(p, t);
    }
    if (p.state === "sit") {
      /* back to work a few seconds after a break (what the hands do while working is workPat) */
      if (!p.typeOn && !p.act && !p.chatWith && t > (p.typeNext || 0) && !ln && !teamCallNow()) p.typeOn = true;
      if (!p.typeOn && t > (p.typeNext || 0)) p.typeNext = t + rand(1, 4);
      simNap(p, t, dt);
      p.statusNow = p.chatWith ? "Chatting with " + p.chatWith.name : p.act && p.act.n === "vcall" ? "In the Friday team call" : ln === "desk" ? (p.act && p.act.n === "eat" ? "Lunch at the desk" : "Lunch at the desk, scrolling the phone") : PLYTIX.on && PLYTIX_TEAM[p.id] ? "Waiting for Plytix to come back" : p.lateToday && DAY.h >= 16.9 ? "Finishing one last thing" : p.walker ? p.walker.text.sit : p.status;
      return;
    }
    st = p.state; tr = p.trip;
  }
  p.mouseOn = false;
  /* on the move or standing somewhere: the next full step is when this part ends (or the next small thing) */
  NAPS[p.idx] = p.dur > 0 ? p.t0 + p.dur : t + dt;
  if (st === "walk") {
    if (p.walkPhone && !p.act && !p.guest && t >= tr.ts && t < tr.ts + tr.w.D) startAct(p, "phone", t, 2.5);
    if ((p.walkCall || (tr.back && tr.callBack)) && !p.act && t >= tr.ts && t < tr.ts + tr.w.D) startAct(p, "call", t, 2.5);
    if (p.walkCall || (tr.back && tr.callBack)) NAPS[p.idx] = Math.min(NAPS[p.idx], p.act ? p.act.t0 + p.act.dur + 0.1 : t + dt, Math.max(t + dt, tr.ts));
    if (p.walkPhone && !p.guest) NAPS[p.idx] = Math.min(NAPS[p.idx], p.act ? p.act.t0 + p.act.dur + 0.6 : t + dt, Math.max(t + dt, tr.ts));
  } else if (st === "stay") {
    /* a little script of moves while standing there */
    if (tr.seq) tr.seq.forEach(function(sq){ if (!sq.done && t - p.t0 >= sq[0]) { sq.done = true; startAct(p, sq[1], t, sq[2]); } if (!sq.done) NAPS[p.idx] = Math.min(NAPS[p.idx], p.t0 + sq[0]); });
  }
 else if (st === "away" && tr && tr.kind === "home") {
    if (!homeNow(p)) startReturn(p, t);
    /* at home: next look at arrival time (or never today) */
    else NAPS[p.idx] = !DAY.closed && (!wfhToday(p) || wfhUntil(p)) && t < arriveH(p) * 3600 ? arriveH(p) * 3600 : Infinity;
  } else if (st === "away" && tr && tr.kind === "lunch") {
    if (lunchNow(p) !== "out") { p.needs.energy = Math.min(1, p.needs.energy + 0.4); moodShift(p, 0.2, "lunch was great"); logEvent("lunch", p, t); startReturn(p, t); }
    else NAPS[p.idx] = LUNCH[p.id] ? Math.max(t + dt, LUNCH[p.id][1] * 3600) : t + dt;
  } else if (st === "away" && p.dur > 0) NAPS[p.idx] = p.t0 + p.dur;
  if (p.act) NAPS[p.idx] = Math.min(NAPS[p.idx], p.act.t0 + p.act.dur + 0.6);
  if (NAPS[p.idx] <= t) NAPS[p.idx] = t + dt;
  simStatus(p, t);
}
/* the next moment a seated person needs a full step */
function simNap(p, t, dt){
  /* busy (an act, a chat, a visitor, answering): what ends it wakes them, the next decision waits until then */
  var free = !p.act && !p.chatWith && !p.visitor && !p.answering;
  var nx = free ? p.decideAt : Infinity, L = LUNCH[p.id], H = 3600, i, rh = RIT_H[p.id];
  if (p.answering) nx = Math.min(nx, p.answering + 0.001);
  if (p.act) nx = Math.min(nx, p.act.t0 + p.act.dur + 0.6);
  if (p.cal) nx = Math.min(nx, p.cal.next);
  var pl = p.guest ? null : planOf(p);
  if (pl && pl.call && !pl.call.done) nx = Math.min(nx, pl.call.at * H);
  if (p.pendingCoffee) nx = Math.min(nx, p.pendingCoffee);
  if (!p.typeOn && free) nx = Math.min(nx, p.typeNext || 0);
  if (p.rollEnd) nx = Math.min(nx, p.rollEnd);
  /* rolling the chair over or back: at the end of each push */
  if (p.rollTo && rollAt(p, t) > 0) { var ra = p.rollOnAt + 2.2, rb = p.rollOffAt !== null && p.rollOffAt !== undefined ? p.rollOffAt + 2.2 : Infinity; nx = Math.min(nx, ra > t ? ra : rb > t ? rb : t + dt); }
  if (STANDERS[p.id]) nx = Math.min(nx, p.standOn ? p.standEnd + dt : free ? (p.standNext || 0) + dt : Infinity);
  if (p.helpAt) nx = Math.min(nx, p.helpAt + dt);
  if (rh) for (i = 0; i < rh.length; i++) if (rh[i] * H > t) nx = Math.min(nx, rh[i] * H + dt);
  if (!p.guest) {
    var lv = leaveOf(p) * H; if (lv > t) nx = Math.min(nx, lv);
    if (L) { if (L[0] * H > t) nx = Math.min(nx, L[0] * H); if (L[1] * H > t) nx = Math.min(nx, L[1] * H); }
    if (DAY.fri) { if (39600 > t) nx = Math.min(nx, 39600); if (41400 > t) nx = Math.min(nx, 41400); }
  }
  NAPS[p.idx] = nx <= t ? t + dt : nx;
}
/* a state reached its end at time te (te <= the tick T). Moves that the drawing already shows as they happen
   (standing up into a walk, the walk into sitting down) keep te; anything that starts a new walk starts at T,
   so nobody ever jumps ahead on screen. */
function simEnd(p, te, T){
  var st = p.state, tr = p.trip, n = p.needs, t = te;
  if (st === "up") { setState(p, "walk", tr.ts, tr.w.D); return; }
  if (st === "down") { p.trip = null; setState(p, "sit", te, 0); p.decideAt = te + rand(3, 8); return; }
  if (st === "walk") {
    if (tr.back && p.guest) { p.trip = null; setState(p, "gone", t, 0); GUESTS.cur = null; GUESTS.next = t + rand(180, 420); }
    else if (tr.back) { if (tr.kind === "coffee") dropCoffee(p, t); setState(p, "down", t, 0.6); p.walkPhone = false; p.walkCall = false; p.act = null; }
    else if (tr.kind === "meeting") setState(p, "away", t, 1800);
    else if (tr.kind === "carry") { p.act = null; setState(p, "away", t, 180); }
    else if (tr.kind === "drill") { p.act = null; var dc = DRILL.cur, di = dc ? dc.team.indexOf(p) : 0; setState(p, "away", t, Math.max(5, (dc ? dc.clear : t + 300) + Math.max(0, di) * 2.4 - t)); }
    else if (tr.kind === "lunch" || tr.kind === "home") setState(p, "away", t, 0);
    else if (tr.kind === "coffee") {
      /* someone already at the machine: wait in line */
      var wait = PEOPLE.some(function(q){ return q !== p && q.state === "coffee"; }) ? rand(5, 9) : 0;
      setState(p, "coffee", t, rand(5, 8) + wait); p.coffeeWait = wait ? t + wait : 0; startAct(p, "sip", t + 1.2 + wait, 3);
    }
    else if (tr.kind === "spot") { p.walkPhone = false; p.act = null; if (p.walkCall) tr.callBack = true; p.walkCall = false; setState(p, "stay", t, tr.stay); if (tr.stayAct) startAct(p, tr.stayAct, t + 0.4, tr.stay - 0.8); if (tr.onArrive) tr.onArrive(p, t); }
    else {
        var q = tr.target;
        if (q.state === "sit" && q.visitor === p && !q.answering) {
          var cd = rand(11, 13.5);
          if (cd < 12.6 && wnewsPending(t) && !p.guest && !q.guest) cd = 12.6;
          setState(p, "visit", t, cd);
          startAct(q, q.remote ? "answer" : "turn", t, cd - 0.3, p);
          startAct(p, p.id === "olivia" && !q.remote ? "swatch" : "talk", t + 0.5, cd - 1.2);
          var busyG = goalNow(q);
          if (!tr.request && !tr.care && !tr.help && !tr.askHelp && !tr.appt && !tr.report && !tr.delegate && !q.remote && tooBusy(q) && busyG) {
            /* not now: a short answer, and a promise to come back once it is done */
            cd = 7; p.dur = cd;
            q.act.dur = cd - 0.3; p.act.dur = cd - 1.2;
            startChat(p, q, t, cd, [choose(["Got a minute?", "Hey, quick thing?", "Do you have a sec?"]),
              choose(["Can it wait? I need " + lc(busyG.g.label) + " done by " + fmtH(busyG.g.due) + ". I'll come find you.",
                "Not right now, sorry. I'm in the middle of " + lc(busyG.g.label) + ". I'll come over after.",
                "Ten minutes? I'm racing a " + fmtH(busyG.g.due) + " deadline. I'll find you!"])]);
            q.owe = { to:p, at:t + rand(360, 900) };
            moodShift(p, -0.04, q.name + " was too busy to talk");
          }
          else if (tr.askHelp) {
            var gl2 = tr.askHelp;
            var opener = tr.topic ? choose(["You're the " + tr.topic + " person. ", "You know " + tr.topic + " stuff better than anyone. ", "Only you can save me here. "]) : "";
            startChat(p, q, t, cd, [opener + choose(["Got five minutes? I'm stuck " + lc(gl2.label) + ".", "Can I steal you for a sec? I'm stuck " + lc(gl2.label) + ".", "Help? I'm stuck " + lc(gl2.label) + " and it's due at " + fmtH(gl2.due) + "."]),
              choose(["Sure, show me.", "Of course. What's going on?", "Yes, pull it up.", "Happy to. Where are you stuck?"]),
              choose(["This part here, it won't behave.", "I tried twice and it still looks wrong lol", "It's this one step that keeps failing."]),
              choose(["Ah, try it the other way round.", "Oh I've seen this. Check the settings first.", "Easy fix, I'll show you.", "That one got me last week too."]),
              choose(["That's it!! Thank you!", "You just saved my afternoon.", "Okay that makes sense. Thanks!"])]);
            startAct(q, "screen", t + 3, cd - 3.5, null); q.act.pt = deskPt(q, 0, 1.0, -1.0);
            moodShift(p, 0.22, q.name + " helped me get unstuck"); p.frus = 0;
            bond(p, q, 0.3, q.name + " helped me get unstuck on " + lc(gl2.label) + ".", "I helped " + p.name + " get unstuck earlier.");
            moodShift(q, 0.08, "I helped " + p.name);
          }
          else if (tr.waited) {
            startChat(p, q, t, cd, [choose(["I saw you were fighting with something earlier, didn't want to bother you. Got a sec now?", "You looked busy before, so I waited. All good now?", "Didn't want to interrupt earlier. Better now?"]),
              choose(["Ha, yes. Crisis over. What's up?", "Thanks for waiting, that was not a good moment lol", "All good now. Go ahead!"])]);
            bond(p, q, 0.08, "", p.name + " waited until I calmed down to come over. Nice of them.");
          }
          else if (tr.appt) {
            startChat(p, q, t, cd, [choose(["It's " + fmtH(DAY.h) + "! Break time, like we said.", "Ready? Our break, remember?", "Okay, " + fmtH(DAY.h) + ". Let's go!"]),
              choose(["Yes! I was waiting for this.", "You remembered! Let's go.", "Perfect timing. I need it."])]);
            p.appt = null; q.appt = null;
            p.pendingCoffee = t + cd + 0.5; p.coffeeWith = q; q.pendingCoffee = t + cd + 2; q.coffeeWith = p;
            bond(p, q, 0.08);
          }
          else if (tr.report && p.report) {
            var rl = p.report.label; p.report = null;
            startChat(p, q, t, cd, [choose(["Done! " + rl + ", sent it over.", "That thing you asked me for, " + lc(rl) + "? Done.", "All set with " + lc(rl) + "."]),
              choose(["That was fast. Thank you!", "Amazing, thanks " + p.name + "!", "Perfect. You're a star."])]);
            bond(p, q, 0.12, q.name + " was happy I got " + lc(rl) + " done so fast.", p.name + " got " + lc(rl) + " done for me today.");
            moodShift(p, 0.1, q.name + " thanked me");
          }
          else if (tr.delegate) {
            var tasks = DELEGATE[q.id] || ["Take a look at something for me"], task = choose(tasks), pl2 = planOf(q);
            if (pl2.goals.some(function(g){ return g.label === task; })) task = tasks[(tasks.indexOf(task) + 1) % tasks.length];
            var due = Math.min(16.6, DAY.h + rand(1, 2.4));
            startChat(p, q, t, cd, [choose(["Could you take " + lc(task) + "? Today if possible.", "Quick favour: " + lc(task) + ", by " + fmtH(due) + "?", "Can I give you one more? " + task + "."]),
              choose(["Sure, I'll add it to my list.", "On it. By " + fmtH(due) + ".", "Yep, leave it with me."]),
              choose(["Thank you!", "You're the best.", "Appreciate it!"])]);
            pl2.goals.push({ label:task, due:due, done:false, from:p, at:DAY.h });
            pl2.goals.sort(function(a, b){ return (a.done ? 99 : a.due) - (b.done ? 99 : b.due); });
          }
          else if (tr.owe) {
            startChat(p, q, t, cd, [choose(["Okay, I'm free now. Sorry about earlier! What did you need?", "Done with my deadline! What was it you wanted?", "Sorry for brushing you off. I'm all yours now."]),
              choose(["No worries! Just a quick question.", "Thanks for coming back!", "All good, it was a small thing.", "Oh you remembered! Okay so..."])]);
            bond(p, q, 0.12, "", p.name + " came back to me after their deadline, like they said.");
          }
          else if (tr.request) startChat(p, q, t, cd, makeRequest(p, t));
          else if (tr.care) {
            q.caredAt = t;
            startChat(p, q, t, cd, choose([["Hey, everything okay?", "Long day, but better now. Thanks."], ["You look like you need a break.", "I really do. Thanks for noticing."], ["Want me to grab you something?", "A coffee would save my life."], ["How are you holding up?", "Hanging in there. Thanks, " + p.name + "."], ["Need a hand with anything?", "I'm okay, but that's sweet of you."]]));
            moodShift(q, 0.25, p.name + " came by to check on me");
            bond(p, q, 0.25, "", p.name + " came by to check on me earlier, that was sweet.");
          }
          else if (tr.help) {
            startChat(p, q, t, cd, choose([["Need napkins? I grabbed some.", "You're a lifesaver, thank you."], ["Here, paper towels. Happens to everyone.", "Thanks! My keyboard survived, barely."], ["Hold on, I've got tissues.", "Thank you! What a mess."]]));
            moodShift(q, 0.2, p.name + " helped me clean up my spill");
            bond(p, q, 0.35, "I helped " + q.name + " clean up a spilled " + drinkOf(q) + " earlier.", p.name + " helped me clean up my spilled " + drinkOf(q) + " earlier. So nice.");
          }
          else startChat(p, q, t, cd);
        } else setState(p, "visit", t, 1.2);
    }
    return;
  }
  if (st === "stay") { if (tr.onLeave) tr.onLeave(p, t); p.act = null; startReturn(p, T); return; }
  if (st === "visit" || st === "coffee") {
    if (st === "coffee") {
      n.coffee = 0; n.energy = Math.min(1, n.energy + 0.45);
      moodShift(p, p.mood.kind === "tired" ? 0.25 : 0.12, p.id === "olivia" ? "a good cup of tea helped" : "the coffee helped");
      p.lastEvent = { kind:"coffee", t:t };
      if (DAY.coffee > 1.8 || R() < 0.3) logEvent("coffee", p, t);
    }
    if (st === "visit" && tr.target.visitor === p) { tr.target.visitor = null; NAPS[tr.target.idx] = 0; }
    startReturn(p, T);
    return;
  }
  if (st === "away" && tr && tr.kind === "drill") {
    p.lastEvent = { kind:"drill", t:t };
    if (DRILL.cur && DRILL.cur.team[0] === p) sayLater(p, choose(["All clear! Back inside, everyone.", "That's the all clear. Back to work!", "Okay, we can go back in."]), T + 2, 3);
    startReturn(p, T); return;
  }
  if (st === "away" && tr && tr.kind === "carry") { p.lastEvent = { kind:"carry", t:t }; startReturn(p, T); return; }
  if (st === "away" && tr && tr.kind === "meeting") {
    n.energy = Math.max(0.2, n.energy - 0.1);
    var longM = R() < 0.4;
    moodShift(p, longM ? -0.12 : -0.04, longM ? "that meeting ran long" : "back-to-back meetings");
    p.lastEvent = { kind:"meeting", t:t };
    logEvent(longM ? "longmeeting" : "meeting", p, t);
    p.cal.next = t + rand(20, 60) * 60;
    startReturn(p, T);
    return;
  }
  p.dur = 0;
}
function simStatus(p, t){
  var kind = p.trip ? p.trip.kind : "";
  if (kind === "home") { p.statusNow = p.state === "away" ? (DAY.holiday ? "Holiday, the office is closed" : DAY.wknd ? "Weekend, back on Monday" : oooToday(p) ? "Out of office today" : wfhToday(p) ? "Working from home today" : DAY.h < 12 ? "Not in yet" : DAY.fri ? "Gone for the weekend" : "Gone for the day") : (p.trip.back ? "Just got in" : "Heading home"); return; }
  if (kind === "lunch") { p.statusNow = p.state === "away" ? (p.id === "carla" ? "Out for lunch" : "Lunch time") : (p.trip.back ? "Back from lunch" : "Heading out for lunch"); return; }
  if (kind === "meeting") p.statusNow = p.state === "away" ? p.walker.text.away : (p.trip.back ? p.walker.text.back : p.walker.text.out);
  else if (kind === "spot") p.statusNow = p.trip.back ? "Heading back to the desk" : p.trip.label;
  else if (kind === "drill") p.statusNow = p.state === "away" ? "Fire drill, waiting outside for the all clear" : p.trip.back ? "Back from the fire drill" : "Fire drill, heading out";
  else if (kind === "carry") p.statusNow = p.state === "away" ? "Taking a fireplace box to the warehouse" : p.trip.back ? "Back from moving a box" : "Carrying a fireplace box";
  else if (kind === "coffee" && p.state === "coffee" && t < (p.coffeeWait || 0)) p.statusNow = "Waiting for the coffee machine";
  else if (kind === "coffee") p.statusNow = drinkOf(p) === "tea" ? (p.trip.back ? "Back with a tea" : "Making a tea") : (p.trip.back ? "Back with a coffee" : "Getting coffee");
  else if (kind === "visit" && p.trip.target.remote) p.statusNow = p.state === "visit" ? "On a video call with " + p.trip.target.name : (p.trip.back ? "Heading back to the desk" : "Walking over to the screens");
  else if (kind === "visit") p.statusNow = p.state === "visit" ? "Chatting with " + p.trip.target.name : (p.trip.back ? "Heading back to the desk" : "Walking over to " + p.trip.target.name);
}

/* ---------- drawing one person from the world state ---------- */
var fwd = new V3(), dv = new V3();
function poseAgent(p, t, dt){
  var r = p.rig, st = p.state, tr = p.trip;
  if (p.guest && p.chip && p.chip.hidden !== (st === "gone")) p.chip.hidden = st === "gone";
  p.root.visible = visAt(p, t);
  p.sayText = bubbleAt(p, t);
  posAt(p, t, p.root.position);
  rollUpdate(p, t);
  standPose(p, t);
  p.posture = postureAt(p, t);
  postureTick(p, t, dt);
  r.walkTarget = 0;
  r.nodTarget = p.chatWith ? (chats.some(function(c){ return c.a === p; }) ? 0.45 : 0.35) : 0;
  var swivelTarget = 0;
  if (st === "gone" || st === "away" || st === "coffee") { r.sit = 0; }
  else if (st === "sit") {
    r.sit = 1 - ease(p.standW || 0);
    var pat = p.typeOn && !p.act && !(p.roll > 0.01) ? workPat(p, t) : 0, typing = pat === 1, mousing = pat === 2;
    p.typeAmp = lerp(p.typeAmp || 0, typing ? 1 : 0, 1 - Math.exp(-dt * 4));
    p.mouseAmp = lerp(p.mouseAmp || 0, mousing ? 1 : 0, 1 - Math.exp(-dt * 3));
    smoothTurn(p, p.sitHeading, dt);
    if (p.act && (p.act.n === "turn" || p.act.n === "answer" || p.act.n === "hoop")) {
      var yaw = p.act.n === "answer" ? camYaw(p) + p.swivel : (p.act.target ? yawTo(p, p.act.target) + p.swivel : 0);
      swivelTarget = (p.act.n === "answer" ? clamp(yaw * 0.5, -1.2, 1.2) : p.act.casual ? clamp(yaw * 0.9, -2.9, 2.9) : clamp(yaw * 0.35, -0.6, 0.6)) * bump(t - p.act.t0, 0, p.act.dur, p.act.casual ? 1.2 : 0.6);
    } else if (p.act && p.act.n === "screen" && p.act.pt) {
      /* looking at a screen together: turn toward a point in the world */
      var sp = p.act.pt, hd2 = Math.atan2(sp.x - p.root.position.x, sp.z - p.root.position.z) - p.sitHeading;
      swivelTarget = clamp(Math.atan2(Math.sin(hd2), Math.cos(hd2)), -1.4, 1.4) * bump(t - p.act.t0, 0, p.act.dur, 1.0);
    }
    if (!p.act && !typing && !mousing && !p.chatWith) swivelTarget += mv(p).swivel * Math.sin(t * 0.7 + (p.mSeed || 0));
    /* the chair stays at whatever angle it was left after a chat */
    if (!p.act && !p.chatWith) swivelTarget += (p.restSwivel || 0) * (typing || mousing ? 0.4 : 1);
    var rsw = raceSwivel(p, t); if (rsw !== null) swivelTarget = rsw;
    p.swivel = lerp(p.swivel || 0, swivelTarget, 1 - Math.exp(-dt * 5));
    if (p.chairG) p.chairG.rotation.y = p.swivel;
  } else {
    p.typeAmp = lerp(p.typeAmp || 0, 0, 1 - Math.exp(-dt * 6));
    p.mouseAmp = lerp(p.mouseAmp || 0, 0, 1 - Math.exp(-dt * 6));
    p.swivel = lerp(p.swivel || 0, 0, 1 - Math.exp(-dt * 5));
    var u = tr && tr.w ? t - tr.ts : -1;
    if (st === "up" && !(tr && tr.w && u >= 0)) { r.sit = 1 - clamp((t - p.t0) / 0.6, 0, 1); smoothTurn(p, p.sitHeading, dt); }
    else if (st === "down") { r.sit = clamp((t - p.t0) / 0.6, 0, 1); smoothTurn(p, p.sitHeading, dt); }
    else if ((st === "walk" || st === "up") && tr && tr.w) {
      if (tr.back && u >= tr.w.D && !p.guest) { r.sit = clamp((u - tr.w.D) / 0.6, 0, 1); smoothTurn(p, p.sitHeading, dt); }
      else {
        r.sit = 0;
        var f = clamp(walkV(tr.w, u) / tr.w.vmax, 0, 1);
        r.walkTarget = f; r.walkW = f;
        if (u > 0 && u < tr.w.D - 0.05) smoothTurn(p, headAt(p, t), dt, 6);
      }
    } else { r.sit = 0; smoothTurn(p, headAt(p, t), dt, 5); }
  }
  emoteTick(p, t, dt);
  var kind = tr ? tr.kind : "";
  if (p.lunchBox) p.lunchBox.visible = st === "sit" && lunchNow(p) === "desk";
  if (p.lunchCard) { var away2 = (kind === "lunch" || kind === "meeting") && !tr.back; if (away2) cardFor(p, kind); p.lunchCard.visible = away2; }
  if (st === "sit" && p.messages && p.messages.length) {
    p.log.push({ who:"them", text:"Back! I got your message: “" + p.messages.join(" / ") + "”. I will get back to you on that." });
    p.messages = [];
    if (focus === p) renderLog(p);
  }
}

/* ---------- camera rig: orthographic isometric ---------- */
/* r is the half-height of the orthographic frame; th is yaw around the hallway, ph the angle from vertical.
   Classic isometric: 35.26 deg elevation (ph = 54.74 deg) at 45 deg yaw. */
var ISO_PH = (90 - 35.264) * Math.PI / 180, ISO_TH = Math.PI / 4;
var view = { tx:0, ty:0.8, tz:-7, r:14, th:ISO_TH + 0.25, ph:ISO_PH };
var goal = { tx:0, ty:0.8, tz:-7, r:14, th:ISO_TH, ph:ISO_PH };
/* QA only: point the camera at a spot, e.g. __look(0.3, 0.8, 7.8, 3) for the counter by the printers */
window.__look = function(x, y, z, r){ goal.tx = x; goal.ty = y; goal.tz = z; goal.r = r || 3; lastInteract = performance.now() / 1000; return "ok"; };
var focus = null, dragging = false, lastInteract = -10, aspect = 1;
var lastMove = performance.now() / 1000, spinTh = 0, spinV = 0, SPIN_AFTER = +((/[?&]spin=(\d+)/.exec(location.search || "") || [])[1] || 120);
["pointermove", "pointerdown", "wheel", "keydown", "touchstart"].forEach(function(ev){ window.addEventListener(ev, function(){ lastMove = performance.now() / 1000; }, { passive:true }); });
var camDir = new V3(), camRight = new V3(), camUp = new V3(), corner = new V3();
function basis(th, ph){
  camDir.set(Math.sin(ph) * Math.sin(th), Math.cos(ph), Math.sin(ph) * Math.cos(th));
  camRight.set(Math.cos(th), 0, -Math.sin(th));
  camUp.crossVectors(camDir, camRight);
}
function fitSize(th){
  basis(th, ISO_PH);
  var u0 = 1e9, u1 = -1e9, v0 = 1e9, v1 = -1e9;
  [-2.9, 2.9].forEach(function(x){ [0, 2.8].forEach(function(y){ [-4.2, 8.0].forEach(function(z){
    corner.set(x, y, z);
    var u = corner.dot(camRight), v = corner.dot(camUp);
    u0 = Math.min(u0, u); u1 = Math.max(u1, u); v0 = Math.min(v0, v); v1 = Math.max(v1, v);
  }); }); });
  return Math.max((v1 - v0) / (2 * 0.9), (u1 - u0) / (2 * aspect * 0.97));
}
function bestPortraitYaw(){
  var best = 0.42, bs = 1e9;
  for (var th = 0.25; th <= 0.8; th += 0.05) { var r = fitSize(th); if (r < bs) { bs = r; best = th; } }
  return best;
}
function defaultGoal(){
  /* portrait screens get a steeper yaw so the hallway runs up the screen */
  var th = aspect < 0.9 ? bestPortraitYaw() : ISO_TH, ph = ISO_PH;
  basis(th, ph);
  var u0 = 1e9, u1 = -1e9, v0 = 1e9, v1 = -1e9;
  [-2.9, 2.9].forEach(function(x){ [0, 2.8].forEach(function(y){ [-4.2, 8.0].forEach(function(z){
    corner.set(x, y, z);
    var u = corner.dot(camRight), v = corner.dot(camUp);
    u0 = Math.min(u0, u); u1 = Math.max(u1, u); v0 = Math.min(v0, v); v1 = Math.max(v1, v);
  }); }); });
  /* top margin 4% of the frame, at least 9% left at the bottom for the entrance and the hint */
  var rr = Math.max((v1 - v0) / (2 * 0.9), (u1 - u0) / (2 * aspect * 0.97));
  var H2 = 2 * rr, extra = H2 - (v1 - v0), top = Math.max(0.04 * H2, extra / 2 - 0.025 * H2);
  var uc = (u0 + u1) / 2, vc = v1 + top - rr;
  goal.tx = camRight.x * uc + camUp.x * vc;
  goal.ty = camRight.y * uc + camUp.y * vc;
  goal.tz = camRight.z * uc + camUp.z * vc;
  /* start close: people and desks fill the screen, the far ends may crop */
  goal.r = rr * (aspect < 0.9 ? 0.88 : 0.9);
  goal.tx = 0; goal.ty = 0.8; goal.tz = 1.3;
  goal.th = nearAngle(view.th, th); goal.ph = ph;
}
function nearAngle(cur, target){ return target + Math.PI * 2 * Math.round((cur - target) / (Math.PI * 2)); }

function resize(){
  var w = stage.clientWidth, h = stage.clientHeight;
  if (!w || !h) return;
  aspect = w / h;
  renderer.setSize(w, h, false);
  if (composer) composer.setSize(w, h);
  if (!focus && performance.now() / 1000 - lastInteract > 2) defaultGoal();
}
if (window.ResizeObserver) new ResizeObserver(resize).observe(stage); else window.addEventListener("resize", resize);
resize();
view.tx = goal.tx; view.ty = goal.ty; view.tz = goal.tz; view.r = goal.r; view.th = goal.th;



/* ---------- knowledge: what each person can tell you (public, generic product knowledge) ---------- */
/* ---------- personality profiles and moods of the day ---------- */
var MOODS = {
  excited:{ e:"\u{1F929}", label:"Excited", v:0.85 },
  great:{ e:"\u{1F604}", label:"Great", v:0.6 },
  good:{ e:"\u{1F642}", label:"Good", v:0.3 },
  okay:{ e:"\u{1F610}", label:"Okay", v:0 },
  tired:{ e:"\u{1F971}", label:"Tired", v:-0.3 },
  stressed:{ e:"\u{1F623}", label:"Stressed", v:-0.4 },
  off:{ e:"\u{1F636}", label:"Off day", v:-0.5 }
};
var PROFILE = {
  luis:{ pron:"he", traits:{ patience:0.5, humour:0.6, chattiness:0.3, stressTol:0.8 },
    moodW:{ excited:1.4, great:2.5, good:3, okay:2, tired:0.8, stressed:0.8, off:0.3 },
    likes:"clean code and a fast page", dislikes:"being pulled out of the zone",
    joke:"If the headphones are on, assume I am deploying.",
    work:["Pushing updates to the product pages","Fixing a layout on the Convectair site","Publishing new product pages","Cleaning up the Cadet menus"] },
  stephanie:{ pron:"she", traits:{ patience:0.8, humour:0.7, chattiness:0.8, stressTol:0.6 },
    moodW:{ excited:2.5, great:2.5, good:2.5, okay:1.5, tired:1, stressed:1, off:0.4 },
    likes:"a flame effect that looks real", dislikes:"blurry fireplace photos",
    joke:"I have seen more flames today than a firefighter.",
    work:["Working through fireplace tickets","Checking flame settings on a new unit","Writing up an Optimyst answer","Reviewing fireplace product copy"] },
  debbie:{ pron:"she", traits:{ patience:0.7, humour:0.6, chattiness:0.7, stressTol:0.4 },
    moodW:{ excited:1, great:2, good:3, okay:2, tired:1.2, stressed:1.6, off:0.4 },
    likes:"a sell sheet with no typos", dislikes:"wattage questions with no room size",
    joke:"Every room is a baseboard opportunity.",
    work:["Updating the baseboard sell sheet","Checking wattages for the heater lineup","Answering a thermostat question","Reviewing Cadet and Convectair specs"] },
  olivia:{ pron:"she", traits:{ patience:0.6, humour:0.8, chattiness:0.6, stressTol:0.6 },
    moodW:{ excited:1.8, great:2.2, good:2.5, okay:1.5, tired:1.2, stressed:1, off:0.4 },
    likes:"good light and lots of white space", dislikes:"stretched logos",
    joke:"Yes, I can make the logo bigger. No, I will not.",
    work:["Retouching product shots for the site","Exporting hero images for the website","Building banners for a campaign","Making social graphics for this week"] },
  carla:{ pron:"she", traits:{ patience:0.9, humour:0.7, chattiness:0.9, stressTol:0.8 },
    moodW:{ excited:2, great:3, good:3, okay:1, tired:0.8, stressed:0.5, off:0.3 },
    likes:"a booth that is built on time", dislikes:"crates that go missing",
    joke:"I have packed more booths than suitcases.",
    work:["Confirming booth shipping for the next show","Booking hotel rooms for the tradeshow","Ordering badges for the team","Planning which products go to the show"] },
  marissa:{ pron:"she", traits:{ patience:0.8, humour:0.7, chattiness:0.7, stressTol:0.7 },
    moodW:{ excited:1, great:2.5, good:3, okay:1.5, tired:1, stressed:0.8, off:0.4 },
    likes:"a clean shared folder", dislikes:"frozen video calls",
    joke:"I have said you are on mute more times than hello.",
    work:["Answering messages from the team","Updating a shared document","Working through my task list","Catching up on email"] },
  stephanieb:{ pron:"she", traits:{ patience:0.7, humour:0.85, chattiness:0.8, stressTol:0.7 },
    moodW:{ excited:1.5, great:2.5, good:2.5, okay:1.5, tired:1, stressed:0.8, off:0.4 },
    likes:"a design that needs zero revisions", dislikes:"logos stretched to fit",
    joke:"I have perfected the can you see my screen face. And the can you move it two pixels left face.",
    work:["Designing a new banner","Working on a layout","Making social graphics","Checking a campaign against the brand guide"] },
  erica:{ pron:"she", traits:{ patience:0.7, humour:0.8, chattiness:0.6, stressTol:0.7 },
    moodW:{ excited:1, great:2, good:2.5, okay:2, tired:1.5, stressed:1.5, off:0.4 },
    likes:"a meeting that ends early", dislikes:"meetings that could have been an email",
    joke:"My calendar has a calendar.",
    work:["Prepping for my next meeting","Catching up on email between calls","Reviewing the launch plan","Updating priorities for the team"] },
  allyson:{ pron:"she", traits:{ patience:0.7, humour:0.6, chattiness:0.6, stressTol:0.7 },
    moodW:{ excited:1, great:2, good:2.5, okay:2, tired:1.5, stressed:1.5, off:0.4 },
    likes:"a clear decision", dislikes:"double-booked afternoons",
    joke:"Back-to-back is my love language.",
    work:["Reviewing priorities between calls","Signing off a few decisions","Catching up on the campaign plan","Writing notes from my last meeting"] },
  nolan:{ pron:"he", traits:{ patience:0.7, humour:0.8, chattiness:0.9, stressTol:0.7 },
    moodW:{ excited:1.5, great:3, good:3, okay:1, tired:0.8, stressed:0.6, off:0.2 },
    likes:"a plan everyone agrees on", dislikes:"surprises in the budget",
    joke:"My door is always open. I'm just never behind it.",
    work:["Catching up with the managers","Talking about the next event","Checking priorities"] },
  elena:{ pron:"she", traits:{ patience:0.95, humour:0.7, chattiness:0.85, stressTol:0.8 },
    moodW:{ excited:1, great:2.5, good:3, okay:1.5, tired:1, stressed:0.8, off:0.3 },
    likes:"a launch that ships on time", dislikes:"specs that change after the photo shoot",
    joke:"I can't tell you what's launching. But it's warm.",
    work:["Going over fireplace specs","Checking a product page","Planning a launch"] },
  tessa:{ pron:"she", traits:{ patience:0.7, humour:0.6, chattiness:0.6, stressTol:0.7 },
    moodW:{ excited:2.5, great:2, good:2.5, okay:1.5, tired:1, stressed:1, off:0.3 },
    likes:"a cold winter", dislikes:"a heater page with the wrong wattage",
    joke:"Every room is a baseboard opportunity.",
    work:["Going over heater specs","Checking a heat product page","Planning the heating season"] },
  grant:{ pron:"he", traits:{ patience:0.85, humour:0.6, chattiness:0.5, stressTol:0.9 },
    moodW:{ excited:0.8, great:2, good:3, okay:2.5, tired:1, stressed:0.6, off:0.3 },
    likes:"a truck that shows up on time", dislikes:"pallets with no labels",
    joke:"Everything ships eventually.",
    work:["Checking a shipment","Counting stock","Sorting out a delivery date"] },
  hana:{ pron:"she", traits:{ patience:0.8, humour:0.75, chattiness:0.7, stressTol:0.8 },
    moodW:{ excited:1, great:2.5, good:3, okay:1.5, tired:1, stressed:0.8, off:0.3 },
    likes:"an invoice that matches the PO", dislikes:"receipts from last quarter",
    joke:"I'll approve it. Right after the cookies.",
    work:["Chasing a receipt","Approving a few invoices","Checking the budget"] },
  itsam:{ pron:"he", traits:{ patience:0.95, humour:0.7, chattiness:0.5, stressTol:0.95 },
    moodW:{ excited:0.5, great:2, good:3.5, okay:2, tired:1, stressed:0.4, off:0.2 },
    likes:"a clean restart", dislikes:"passwords on sticky notes",
    joke:"Have you tried turning it off and on again?",
    work:["Updating a laptop","Resetting a password","Checking the Wi-Fi"] }
};
function rollMood(p){
  var w = PROFILE[p.id].moodW, tot = 0, k;
  for (k in w) tot += w[k];
  var r = R() * tot;
  for (k in w) { r -= w[k]; if (r <= 0) break; }
  p.mood = { kind:k, base:k, v:MOODS[k].v };
  p.moodWhy = k === "excited" ? (p.id === "stephanie" ? "a new fireplace is about to launch" : "something good is coming this week")
    : k === "stressed" ? "deadlines everywhere" : k === "tired" ? "it has been a long week of deadlines" : k === "off" ? "it is one of those slow, heavy work days" : "";
}
function recomputeMood(p){
  var m = p.mood, v = m.v, prof = PROFILE[p.id];
  if (m.base === "off" && v < 0.3) { m.kind = "off"; return; }
  if (DAY.homeSoon && v > 0.4) p.moodWhy = DAY.fri ? "the weekend is almost here" : "home time is almost here";
  else if ((DAY.key === "early" || DAY.key === "morning") && v < 0) p.moodWhy = p.needs.coffee > 0.4 ? "it is early and I have not had my " + drinkOf(p) + " yet" : "mornings are not my thing";
  else if (DAY.key === "slump" && v < 0) p.moodWhy = "the after lunch slump is real";
  else if (DAY.load > 1.25 && v < 0) p.moodWhy = DAY.wdName === "Monday" ? "it is Monday, enough said" : "this week has been long";
  if (v > 0.7) m.kind = m.base === "excited" || DAY.homeSoon ? "excited" : "great";
  else if (v > 0.4) m.kind = "great";
  else if (v > 0.15) m.kind = "good";
  else if (v > -0.15) m.kind = "okay";
  else m.kind = p.needs.energy < 0.35 || prof.traits.stressTol > 0.6 ? "tired" : "stressed";
}
/* nobody stays in one mood all day: every few minutes the base mood moves on, and little things lift or sink it */
var LIFT = ["a small win just landed", "someone said thanks for my work", "that task finally closed", "good news from a customer", "the playlist is on point today", "lunch was great"];
var SINK = ["a task came back with changes", "the printer jammed again", "an email ruined my flow", "that page is fighting me", "the wifi is being weird"];
function moodDrift(p, t){
  if (!p.moodNext) p.moodNext = t + rand(60, 180);
  if (t < p.moodNext) return;
  p.moodNext = t + rand(120, 300);
  var w = PROFILE[p.id].moodW, tot = 0, k, cur = p.mood.base;
  for (k in w) if (k !== cur) tot += w[k];
  var r = R() * tot;
  for (k in w) { if (k === cur) continue; r -= w[k]; if (r <= 0) break; }
  p.mood.base = k;
  if (R() < 0.6) { var up = MOODS[k].v >= MOODS[cur].v; moodShift(p, up ? rand(0.15, 0.35) : -rand(0.1, 0.25), choose(up ? LIFT : SINK)); }
}
function moodShift(p, dv, why){
  p.mood.v = clamp(p.mood.v + dv, -1, 1);
  if (why) p.moodWhy = why;
  recomputeMood(p);
}

/* ---------- topic knowledge (public, generic) ---------- */
var KB = {
  nolan:{ qa:[{ q:"What's the plan?", k:["plan","plans","priorities","events","event","show","budget","quarter","strategy"], a:"Big picture: strong fireplace season, the next show, and a clean launch calendar. Erica and Allyson have the details." }], fallback:"I'm just here to catch up with Erica and Allyson. Ask me about plans or events." },
  elena:{ qa:[{ q:"What's launching in fireplaces?", k:["fireplace","fireplaces","flame","launch","new","ignite","optimyst","revillusion","specs"], a:"A couple of nice fireplace updates are coming. Specs first, then photos, then Luis puts them on the site." }], fallback:"I'm here to see Stephanie and Luis about fireplaces. Ask me about the lineup." },
  tessa:{ qa:[{ q:"What's new in heat?", k:["heat","heater","heaters","baseboard","baseboards","convectair","cadet","launch","specs"], a:"Heating season is here. Baseboards and fan heaters are moving, and a few specs are getting updated on the site." }], fallback:"I'm here to see Erica and Luis. Ask me about heaters." },
  grant:{ qa:[{ q:"When does it ship?", k:["ship","shipping","delivery","truck","stock","warehouse"], a:"Most orders go out in a couple of days. The big trucks come Thursdays." }], fallback:"I'm just visiting! Ask me about shipping or stock." },
  itsam:{ qa:[{ q:"Can you fix my laptop?", k:["fix","laptop","computer","wifi","password","screen","broken","blue"], a:"Sure. First question: have you tried turning it off and on again?" }], fallback:"I'm just here to fix a computer." },
  hana:{ qa:[{ q:"Why are you here?", k:["why","here","visit","visiting","meeting"], a:"Just catching up with Erica and Allyson. Quick sync, then I'm out." }], fallback:"I'm just here to see Erica and Allyson." },
  stephanie:{ qa:[
    { q:"What is Optimyst?", k:["optimyst","water vapour","water vapor","vapour","vapor","mist","steam","smoke"], a:"Optimyst uses ultrasonic water vapour lit by LEDs, so the flames and smoke look real and you can put your hand right through them. You just top up the water tank now and then." },
    { q:"What is Revillusion?", k:["revillusion","firebox","log set","logs","brick"], a:"Revillusion is the built-in firebox line. It layers a realistic flame over a detailed log set and a brick-look interior, so it reads like a real wood fire from across the room." },
    { q:"Tell me about Ignite linear fireplaces", k:["ignite","linear","long fireplace","wide","evolve"], a:"Ignite is the linear range. Long, clean flame bands you can recess into a wall or a media unit, with lots of flame colour and ember bed options." },
    { q:"Built-in or wall-mount?", k:["built-in","built in","recess","wall-mount","wall mount","hang","install","insert"], a:"Wall-mount is the quick win: hang it like a TV. Built-in means framing it into the wall for a flush look, more work but very clean. Inserts go into an existing fireplace opening." },
    { q:"Plug-in or hard-wired?", k:["plug","hardwire","hard-wired","hardwired","outlet","electrician","wiring","voltage"], a:"Many units plug into a standard household outlet. Bigger ones can be hard-wired, and that is a job for a licensed electrician. Always check the installation manual for the exact model." },
    { q:"How do I choose a size?", k:["size","how big","width","measure","which size"], a:"Measure the wall first. A fireplace that fills about a third to half of the wall width usually looks balanced, and if a TV goes above, leave room for viewing height." },
    { q:"Is it safe around kids and pets?", k:["safe","safety","kids","children","pets","touch","hot glass","cool to the touch"], a:"Electric fireplaces are a lot friendlier than a wood fire: no sparks or embers, and the Optimyst flame is just mist and light, so it is cool to the touch. Always follow the clearances in the manual for the exact model." },
    { q:"Can I use the flame without heat?", k:["without heat","no heat","flame only","separately","heat off","summer"], a:"Yes. You can run the flame effect on its own all year and switch the heater on only when you want the warmth." }
  ], fallback:"Hmm, not sure about that one. Ask me about Optimyst, Revillusion, Ignite, sizing or installation and I am all yours." },
  debbie:{ qa:[
    { q:"What size baseboard do I need?", k:["wattage","watts","watt","how many","square feet","sq ft","room size","what size"], a:"Rule of thumb: about 10 watts per square foot for a typical room with 8 ft ceilings. A 150 sq ft bedroom lands around 1500 W. Older, drafty or high-ceiling rooms need more." },
    { q:"Cadet or Convectair?", k:["cadet","convectair","difference","which brand"], a:"Both are in the family. Cadet is known for baseboards and wall heaters that just work. Convectair is all about quiet, even convection heat with a clean design. It comes down to the room and the look you want." },
    { q:"Fan-forced or convection?", k:["fan","fan-forced","forced","convection","quiet","noise","silent"], a:"Fan-forced heaters warm a room fast, great for bathrooms and entryways. Convection heaters are silent and give a gentle, even heat, nice for bedrooms and living spaces." },
    { q:"Which thermostat should I use?", k:["thermostat","programmable","smart","line voltage","control"], a:"Electric baseboards usually pair with a line-voltage thermostat. A programmable or smart one lets you drop the temperature at night and save energy." },
    { q:"120V or 240V?", k:["120","240","voltage","volts"], a:"Most permanent baseboards run on 240V and are hard-wired by an electrician. 120V models exist for smaller spaces. Match the heater voltage to the circuit, always." },
    { q:"Where should a baseboard go?", k:["where should","placement","under a window","window","position"], a:"Under a window is the classic spot, because it counters the cold air coming off the glass. Keep furniture and curtains clear of the heater." }
  ], fallback:"That is outside my heaters corner. Try me on wattage, Cadet vs Convectair, thermostats or fan-forced vs convection." },
  olivia:{ qa:[
    { q:"sRGB or CMYK?", k:["srgb","cmyk","colour profile","color profile","profile","print","rgb"], a:"sRGB for anything on a screen, CMYK for print. Export web images in sRGB or the colours shift, I promise." },
    { q:"What image size for the web?", k:["image size","pixels","px","resolution","dimensions","export","how wide"], a:"For a full-width hero I export around 2400 px wide, product tiles around 1200 px. Then compress to WebP or a good JPG so pages load fast." },
    { q:"How do you shoot products?", k:["photo","photography","shoot","lifestyle","studio","camera","background"], a:"Two kinds: clean studio shots on a consistent background for product pages, and lifestyle shots in real rooms so people can picture it at home." },
    { q:"What are the brand colours?", k:["brand colour","brand color","palette","red","colours","colors"], a:"Dimplex red does the heavy lifting, with lots of white space and warm neutrals around it. Red is an accent, not a background for everything." },
    { q:"How do you retouch product shots?", k:["retouch","retouching","clean up","photoshop","cutout"], a:"Clean the dust and reflections, even out the colour so every finish matches the real product, then a clean cutout or a consistent background. The flame has to look like the real flame, no fake glow." },
    { q:"Who makes the banners and social graphics?", k:["banner","banners","social graphic","graphics","campaign","ads"], a:"That's me. Website banners, social posts, email headers, all of it. Same photos, cropped and laid out for each channel." },
    { q:"Can we make the logo bigger?", k:["logo","bigger","larger"], a:"Ha. The logo is exactly the size it needs to be. Give it room to breathe instead." },
    { q:"Any tips for social images?", k:["social","instagram","facebook","post","story","stories"], a:"Square or 4:5 for feeds, 9:16 for stories. Keep text short and big, and let the flame or the room do the talking." }
  ], fallback:"Not my area, but if it has pixels I can probably help. Ask me about image sizes, colour profiles or product photos." },
  luis:{ qa:[
    { q:"Where are the manuals?", k:["manual","manuals","instructions","guide","pdf","download","documents"], a:"Open the product page and scroll to the documents section. Manuals, install guides and spec sheets live there as downloads." },
    { q:"Where is the spec sheet?", k:["spec","specs","specification","dimensions","spec sheet"], a:"Same place: product page, documents section. Key specs are also listed on the page itself, so you may not even need the PDF." },
    { q:"How do I find a dealer?", k:["dealer","retailer","where to buy","buy","store","near me","purchase"], a:"Use Where to Buy on the site. Enter your postal code and it lists retailers near you." },
    { q:"How do I find a product?", k:["search","find a product","model number","model","product"], a:"Use the search bar at the top and type the model number or the product name. The model number is the fastest way." },
    { q:"Which sites do you run?", k:["sites","website","websites","convectair","cadet","dimplex site"], a:"Dimplex, Convectair and Cadet. Same team, three sites, a lot of product pages." },
    { q:"What are you listening to?", k:["music","listening","headphones","song","playlist"], a:"Something with a steady beat. Helps me push pages without distractions." }
  ], fallback:"Not sure on that one. Anything about the website, manuals or finding a dealer, I can help." },
  erica:{ qa:[
    { q:"What are the priorities this week?", k:["priority","priorities","this week","focus","important","goal"], a:"Launch pages first, then the seasonal campaign. Everything else goes on the list." },
    { q:"Can we meet?", k:["meet","meeting","call","sync","catch up","calendar","invite"], a:"Absolutely. Send me an invite. Fair warning, my calendar has a calendar." },
    { q:"I have a new idea", k:["idea","proposal","suggest","new project"], a:"Love it. Let's put it on the agenda and look at it together." },
    { q:"Who should I ask about what?", k:["who should","who knows","who handles","ask about"], a:"Stephanie for fireplaces, Debbie for heat, Olivia for design and Luis for the websites. Carla knows where everything is." }
  ], fallback:"Good question. Let's put it on the agenda." },
  allyson:{ qa:[
    { q:"What is the plan for this quarter?", k:["plan","quarter","roadmap","priorities","goal"], a:"Keep the product pages sharp, support the launches and measure what works. We review it every week." },
    { q:"Can we sync?", k:["sync","meet","meeting","call","calendar","invite"], a:"Yes, grab fifteen minutes on my calendar. If it is blocked, I am probably already in one." },
    { q:"I need a decision", k:["decision","decide","approve","approval","sign off"], a:"Send me the options and your recommendation. I will look at it between meetings." },
    { q:"Who handles what?", k:["who handles","who knows","who should","team"], a:"Stephanie owns Flame, Debbie owns Heat, Olivia designs, Luis runs the websites and Carla keeps us all moving." }
  ], fallback:"Let's put it on the agenda for the next sync." },
  carla:{ qa:[
    { q:"What's the next tradeshow?", k:["tradeshow","trade show","next show","next event","expo","show schedule","dates"], a:"There is always a next one! I keep the full show schedule on my laptop. Tell me which show and I will check the dates." },
    { q:"How do you set up a booth?", k:["booth","set up","setup","floor plan","build the booth"], a:"Floor plan first, then power drops, then the displays go in. Fireplaces need power and a little breathing room, so I plan the booth around the live units." },
    { q:"How do the displays get there?", k:["ship","shipping","freight","crate","crates","displays","pallet","logistics"], a:"Everything ships in crates weeks ahead to the show warehouse, then it gets delivered to the booth. Golden rule: label every crate twice." },
    { q:"Which products go to the show?", k:["which products","bring","what goes","lineup","units"], a:"New launches first, then the best sellers people want to see in person. Flame always gets the front of the booth, it pulls people in." },
    { q:"How do I get a show badge?", k:["badge","badges","register","registration","pass"], a:"Send me your name and the days you will be there and I will register you. Badges are usually picked up on site." },
    { q:"Who books the travel?", k:["travel","hotel","flight","booking","trip"], a:"Me! Hotels near the venue go fast, so I book early. Tell me your dates and I will sort it out." },
    { q:"Who can help with fireplaces?", ref:true, k:["fireplace","flame","optimyst","ignite","revillusion"], a:"That's Stephanie! Second desk on the right. She knows every flame effect by heart." }
  ], fallback:"Not sure, but I can find out. On it!" },
  marissa:{ qa:[
    { q:"Are you working remotely?", k:["remote","remotely","working from","on the call"], a:"Yes, I work remotely and join the team on calls. Ping me anytime." },
    { q:"Can you hear me?", k:["hear","mute","muted","audio","mic","microphone","sound"], a:"Loud and clear. If I freeze, it is my wifi, not me." },
    { q:"How do you stay in the loop?", k:["loop","updates","stay in touch","the office","come in"], a:"Team calls, shared files and a lot of quick messages. I am on every team call." },
    { q:"How do I reach you?", k:["reach","contact","ping","message you","email"], a:"Just message me. Green dot means go." },
    { q:"What are your hours?", k:["time zone","timezone","hours","your schedule"], a:"Same hours as the team, so ping me anytime during the day." }
  ], fallback:"Hmm, you cut out for a second there. Can you say that again?" },
  stephanieb:{ qa:[
    { q:"What are you working on?", k:["design team","designers","designs","working on","priorities","projects"], a:"Holiday campaign banners and social graphics. Olivia, Marissa and I share the design work." },
    { q:"Can you look at my design?", k:["review","feedback","look at","check my","approve"], a:"Send it over, happy to be a second pair of eyes on spacing and brand colors." },
    { q:"Are you working remotely?", k:["remote","remotely","working from","on the call"], a:"Yes, I work remotely and I am on the call with the team all day." },
    { q:"Can you see my screen?", k:["screen","share","camera","video"], a:"Yes, I can see it. Go ahead." },
    { q:"How do I reach you?", k:["reach","contact","ping","message you","email"], a:"Message me anytime. I am always online during the day." },
    { q:"How do we work together?", k:["work together","the office","come in","collaborate"], a:"Send me the file or drop it in the shared folder, and I will pick it up right away." }
  ], fallback:"Sorry, my wifi is being dramatic. What was that?" }
};

if (MARISSA_IN) {
  KB.marissa.qa = [
    { q:"Are you in the office?", k:["remote","remotely","working from","on the call","in the office","this week"], a:"Yes, all this week! The desk in the back corner is mine." },
    { q:"How is the office?", k:["office","desk","corner","like it"], a:"I love it. Real coffee and real people, no frozen video." },
    { q:"How do you stay in the loop?", k:["loop","updates","stay in touch","shared files"], a:"Shared files and quick chats. This week the quick chats are in person." },
    { q:"How do I reach you?", k:["reach","contact","ping","message you","email"], a:"Come by the corner desk, or message me anytime." }
  ];
  KB.marissa.fallback = "Sorry, I was deep in a shared folder. What was that?";
  PROFILE.marissa.joke = "This week nobody can tell me I am on mute.";
  PROFILE.marissa.dislikes = "a messy shared folder";
}
/* ---------- conversation: intents + live state ---------- */
var INTENTS = [
  { id:"greet", k:["hi","hello","hey","good morning","good afternoon","morning","hiya","yo","howdy"] },
  { id:"bye", k:["bye","goodbye","see you","see ya","later","good night","ciao","talk later"] },
  { id:"thanks", k:["thanks","thank you","thx","cheers","appreciate","ty"] },
  { id:"how", k:["how are you","how r u","how are u","how you doing","how's it going","hows it going","how are things","you ok","are you ok","you okay","are you okay","feeling","how do you feel","you good","how ya doing"] },
  { id:"doing", k:["what are you doing","what are you up to","what you doing","whatcha doing","what's up","whats up","working on","up to","what r u doing","doing now"] },
  { id:"day", k:["how's your day","hows your day","how is your day","how was your day","your day","day going","good day"] },
  { id:"busy", k:["are you busy","you busy","busy","got a minute","have a minute","got a sec","free right now","quick question","can i interrupt"] },
  { id:"coffee", k:["want a coffee","want coffee","coffee","latte","espresso","cup of tea","tea","grab a drink"] },
  { id:"where", k:["where is","where's","wheres","where are","seen"] },
  { id:"why", k:["why","how come","what happened","really","how so"] },
  { id:"weather", k:["weather","rain","raining","snow","cold out","sunny","hot outside","outside"] },
  { id:"weekend", k:["weekend","saturday","sunday","friday","plans","vacation","holiday"] },
  { id:"lunch", k:["lunch","hungry","eat","food","dinner","snack"] },
  { id:"joke", k:["joke","funny","make me laugh","something funny"] },
  { id:"who", k:["who are you","what do you do","your job","your role","what's your role","what is your job"] },
  { id:"mood", k:["mood","happy","sad","stressed","tired"] },
  { id:"time", k:["what time","time is it","the time","what day","which day","what's the date","date today"] },
  { id:"home", k:["go home","going home","when do you leave","leave today","finish today","clock out","home time","end of the day","done for the day","when are you done"] },
  { id:"news", k:["what's new","whats new","anything new","news","gossip","what happened today","anything happen","did i miss","what did i miss"] },
  { id:"week", k:["your week","the week","this week","week going","monday","long week"] },
  { id:"team", k:["team working on","projects","what is the team","whats the team","what's the team","busy with","priorities","ember","qr","downloads","what's going on","whats going on","going on"] },
  { id:"opinion", k:["think of","think about","opinion","like working with","what about","how is"] },
  { id:"fav", k:["favorite","favourite","best part","love about","like about your job","enjoy"] },
  { id:"help", k:["help","can you help","need help","help me","assist"] },
  { id:"xmas", k:["christmas","holidays","secret santa","presents","gifts","decorations","tree","ugly sweater","santa"] }
];
function lev(a, b){
  if (Math.abs(a.length - b.length) > 1) return 9;
  var m = a.length, n = b.length, prev = [], cur = [], i, j;
  for (j = 0; j <= n; j++) prev[j] = j;
  for (i = 1; i <= m; i++) {
    cur = [i];
    for (j = 1; j <= n; j++) cur[j] = Math.min(prev[j] + 1, cur[j - 1] + 1, prev[j - 1] + (a[i - 1] === b[j - 1] ? 0 : 1));
    prev = cur;
  }
  return prev[n];
}
function norm(s){ return " " + s.toLowerCase().replace(/[’']/g, "'").replace(/[^a-z0-9' -]/g, " ").replace(/\s+/g, " ").trim() + " "; }
function phraseScore(s, words, kw){
  if (s.indexOf(" " + kw + " ") >= 0) return kw.split(" ").length * 2;
  if (kw.indexOf(" ") < 0 && kw.length >= 5) {
    for (var i = 0; i < words.length; i++) if (words[i].length >= 4 && lev(words[i], kw) <= 1) return 1;
  }
  return 0;
}
function personIn(s){
  if (/ (benoit|stephanie b) /.test(s)) return BY.stephanieb;
  for (var i = 0; i < ALL.length; i++) if (s.indexOf(" " + ALL[i].name.toLowerCase().replace(".", "")) >= 0) return ALL[i];
  if (/ (your )?bosse?s? /.test(s)) return BY.erica;
  return null;
}
function fresh(p, arr){
  if (!p.usedLoaded) { p.usedLoaded = true; try { p.used = JSON.parse(localStorage.getItem("vo.used." + p.id) || "[]"); } catch (e) {} }
  var opts = arr.filter(function(x){ return p.used.indexOf(x) < 0; });
  var pick = choose(opts.length ? opts : arr);
  p.used.push(pick); if (p.used.length > 24) p.used.shift();
  try { localStorage.setItem("vo.used." + p.id, JSON.stringify(p.used)); } catch (e) {}
  return pick;
}
function pr(q){ return PROFILE[q.id].pron; }
function cap(s){ return s.charAt(0).toUpperCase() + s.slice(1); }
function drinkOf(p){ return p.id === "olivia" || p.id === "debbie" ? "tea" : "coffee"; }
var ACT_TEXT = {
  phone:"Checking a message real quick", sip:"Having a sip of coffee", stretch:"Stretching, too much screen time",
  leanBack:"Taking a ten second breather", headphones:"Fixing my headphones", swatch:"Comparing colour swatches",
  leanFire:"Staring at this flame effect, something is off", point:"Checking on the wall heater", wave:"Waving at someone",
  checklist:"Going through the booth checklist", eat:"Lunch at the desk", yawn:"Fighting a yawn", rubeyes:"Resting my eyes for a second", facepalm:"Why is this happening", fist:"Done! Feels good", warmhands:"Warming up my hands", tidy:"Tidying up the desk", lookdown:"Typing away", write:"Writing it down in my notebook", chin:"Thinking this one through", wipe:"Cleaning up my spilled drink, don't ask", call:"On the phone with a venue"
};
function doingNow(p){
  var tr = p.trip, t = WT();
  if (p.id === "luis" && p.lastRequest && t - p.lastRequest.t < 180 && !tr && !p.chatWith) return "Working on " + p.lastRequest.from + "'s request, " + p.lastRequest.task;
  if (tr) {
    if (tr.kind === "coffee") return tr.back ? "Walking back with my " + drinkOf(p) : "Grabbing a " + drinkOf(p) + ", back in a sec";
    if (tr.kind === "visit") return tr.back ? "Heading back to my desk" : (p.state === "visit" ? "Chatting with " + tr.target.name : "On my way to see " + tr.target.name);
    if (tr.kind === "meeting") return tr.back ? "Just walking back from a meeting" : "Heading to a meeting";
  }
  if (p.chatWith) return "Chatting with " + p.chatWith.name;
  if (p.restartUntil && t < p.restartUntil) return "Waiting for my computer to restart";
  if (p.act && p.act.n === "sip") return "Having a sip of " + drinkOf(p);
  if (p.act && p.act.n === "vcall") return "In the Friday team call";
  if (p.frus > 0.5 && p.frusWhy) return "A bit frustrated, " + p.frusWhy;
  if (p.act && p.act.plan) return "On a call, back in a few minutes";
  if (p.dnd > t) return "Headphones on, trying to focus";
  if (p.act && p.act.n === "sip" && drinkOf(p) === "tea") return "Having a sip of tea";
  if (p.act && ACT_TEXT[p.act.n]) return ACT_TEXT[p.act.n];
  if (p.lastEvent && t - p.lastEvent.t < 25) {
    if (p.lastEvent.kind === "meeting") return "Just got back from a meeting";
    if (p.lastEvent.kind === "coffee") return "Just got back with a " + drinkOf(p);
  }
  var gn = goalNow(p);
  if (gn) return gn.g.label + (gn.urg > 0.2 ? ", it has to be done by " + fmtH(gn.g.due) : "");
  return p.workNow || (p.workNow = choose(PROFILE[p.id].work));
}
function locate(q){
  var P = pr(q), tr = q.trip;
  if (q.remote) return (q.chatWith ? cap(P) + " is on the big screen by the logo, on a call with " + q.chatWith.name : cap(P) + " is on the big screen by the logo, working remotely") + ". " + doingNow(q) + ".";
  if (q.state === "away") return cap(P) + " is in a meeting. Should be back soon.";
  if (tr && tr.kind === "meeting") return tr.back ? cap(P) + " is walking back from a meeting." : cap(P) + " is heading out to a meeting.";
  if (tr && tr.kind === "coffee") return cap(P) + " is getting coffee by the entrance.";
  if (tr && tr.kind === "visit") return q.state === "visit" ? cap(P) + " is over at " + tr.target.name + "'s desk." : cap(P) + " is walking over to " + tr.target.name + ".";
  if (q.chatWith) return "At " + (P === "he" ? "his" : "her") + " desk, chatting with " + q.chatWith.name + ".";
  return "At " + (P === "he" ? "his" : "her") + " desk. " + doingNow(q) + ".";
}
var OPEN = {
  excited:["Honestly? Fantastic.","Really good, I can't sit still today.","Amazing, actually."],
  great:["Great, thanks!","Doing really well.","Pretty great today."],
  good:["Good, thanks.","Not bad at all.","Doing well."],
  okay:["Okay, I guess.","Fine. Just one of those days.","Can't complain. Well, I could."],
  tired:["A bit tired, honestly.","Running low on energy.","Tired. Very tired."],
  stressed:["Honestly, not my best day.","Stressed, if I'm honest.","Juggling too many things right now."],
  off:["Bit of an off day, work-wise.","Slow day, honestly. Lots on my plate.","Hanging in there, busy day."]
};
function howReply(p){
  var n = p.needs, m = p.mood.kind, prof = PROFILE[p.id], bits = [fresh(p, OPEN[m])], why = p.moodWhy;
  var t = WT();
  if (DAY.homeSoon && p.mood.v > 0.3) { bits.push(fresh(p, DAY.fri ? ["It's Friday and it's almost five!","Weekend mode is loading."] : ["Almost home time!","The finish line is in sight."])); why = DAY.fri ? "the weekend is almost here" : "home time is almost here"; }
  else if ((DAY.key === "early" || DAY.key === "morning") && n.energy < 0.55) { bits.push(fresh(p, ["Not fully awake yet.","Still booting up, honestly."])); why = "it is early and the " + drinkOf(p) + " has not kicked in"; }
  else if (p.lastEvent && t - p.lastEvent.t < 60 && p.lastEvent.kind === "chat" && (m === "great" || m === "good" || m === "excited")) { bits.push("Just had a good chat with " + p.lastEvent.with + "."); why = "talking to " + p.lastEvent.with + " always helps"; }
  else if (n.energy < 0.3 || m === "tired") { bits.push(fresh(p, ["Long day already.","Could use a nap, honestly."])); why = p.moodWhy || "it has been a long day and it is not over"; }
  else if (n.coffee > 0.7) { bits.push(fresh(p, ["I really need a " + drinkOf(p) + ".", cap(drinkOf(p)) + " would fix a lot right now."])); why = "I have not had my " + drinkOf(p) + " yet"; }
  else if (n.focus > 0.75 && p.typeOn && p.mood.v >= 0) { bits.push(fresh(p, ["In the zone today.","Head down, getting stuff done."])); why = "I finally have a quiet stretch to work"; }
  else if (why && (m === "stressed" || m === "tired" || m === "off" || m === "excited")) bits.push(cap(why) + ".");
  if (prof.traits.chattiness > 0.7 && R() < 0.5) bits.push("How about you?");
  return { text:bits.join(" "), reason:why || "it is just that kind of day" };
}
var SMALL = {
  weather:{
    stephanie:["Cold outside? Perfect fireplace weather.","Whatever it is outside, the flame effect says cozy."],
    debbie:["Cold days are baseboard days. I'm not complaining.","If it's chilly, someone needs a heater, and I know a few."],
    _:["Haven't looked outside in hours, honestly.","Grey out there, but it's warm in here.","Nice enough. I'll see it at lunch, maybe."]
  },
  weekend:{
    erica:["Let's focus on this week. My calendar already has plenty to say.","This week is all about the launch pages."],
    luis:["This week? Pushing product pages, as always.","Let's talk about this week: more pages going live."],
    carla:["This week is all about the next tradeshow.","Next up for me is the next show on the calendar."],
    _:["Let's stick to this week, there is plenty going on.","This week is busy enough, honestly.","Plenty on the list this week."]
  },
  lunch:{
    carla:["I'm going in a bit, want me to grab you something?","Lunch sounds great, I'll ask around who's in."],
    _:["Soon, I hope. My stomach agrees.","Not yet, trying to finish this first.","Already thinking about it, honestly."]
  }
};
function smallTalk(p, kind){
  var set = SMALL[kind], arr = set[p.id] || set._;
  return fresh(p, arr);
}
function moodTone(p, text){
  var m = p.mood.kind, prof = PROFILE[p.id];
  if ((m === "stressed" || m === "tired") && prof.traits.chattiness < 0.75) return text.split(". ")[0].replace(/\.?$/, ".");
  if ((m === "great" || m === "excited") && prof.traits.humour > 0.65 && R() < 0.25) return text + " " + prof.joke;
  return text;
}
/* guardrail: avatars talk about work only. Personal topics get a polite, in-character redirect. */
var PRIVATE = [
  "salary","salaries","paycheck","paycheque","payroll","wage","wages","your pay","pay you","get paid","you paid","how much do you make","how much do you earn","how much money","bonus","bonuses","pay raise","get a raise","income","compensation","pension","401k",
  "your family","your kids","your kid","your children","your child","have kids","have children","any kids","your son","your daughter","your baby","pregnant","pregnancy","your husband","your wife","your spouse","your partner","boyfriend","girlfriend","married","marriage","marry","wedding","divorce","divorced","are you single","dating","relationship","relationships","crush","your mom","your dad","your mother","your father","your parents","your sister","your brother","siblings","in-laws",
  "your age","how old","old are you","birthday","were you born","year of birth",
  "your health","are you sick","you sick","you ill","illness","disease","doctor","hospital","medical","medication","medicine","therapy","therapist","mental health","diagnosis","injury","surgery","covid","vaccine","vaccinated",
  "your address","home address","where do you live","where you live","do you live","your house","your apartment","neighborhood","neighbourhood","phone number","cell number","personal email","where are you from","hometown","what city are you","which city are you","what country are you",
  "religion","religious","church","mosque","synagogue","god","pray","faith","christian","muslim","jewish","catholic","atheist",
  "politics","political","vote","voting","voted","election","president","prime minister","political party","democrat","republican","liberal","conservative","left wing","right wing","trump","biden","trudeau",
  "immigration","immigrant","visa","citizen","citizenship","green card","passport","work permit","deport",
  "lawyer","lawsuit","sue","hr","human resources","fired","get fired","quit","quitting","resign","resignation","disciplinary","layoff","layoffs","laid off","performance review","harassment",
  "gossip","rumor","rumors","rumour","rumours","drama","think of your boss","think about your boss","your boss like","is your boss","bosses like","who is the worst","best friend","your opinion of","opinion about",
  "weekend plans","vacation","holiday plans","your pet","your pets","your dog","your cat","have a cat","have a dog","have pets","have a pet","any pets","hobby","hobbies","sexual","sex","drunk","alcohol","beer","wine","party tonight","your social media","your instagram","your facebook","tiktok","personal life","private life","your life"
];
var FUZZY_PRIVATE = ["salary","salaries","paycheck","married","divorced","religion","politics","pregnant","boyfriend","girlfriend","birthday","immigration","citizenship","hospital","medication","lawsuit","harassment","resignation","gossip"];
var WORK_NUDGE = {
  nolan:"Ask me about dealers instead.", elena:"Ask me about customers instead.", tessa:"Ask me about launches instead.", grant:"Ask me about shipping instead.", hana:"Ask me about budgets instead.", itsam:"Ask me about laptops instead.",
  luis:"Ask me about the website, manuals or finding a dealer.",
  stephanie:"Ask me about fireplaces instead.",
  debbie:"Ask me about baseboards.",
  olivia:"Ask me about images, banners or colour profiles.",
  carla:"Ask me about the next tradeshow.",
  erica:"Ask me about this week's priorities.",
  allyson:"Ask me about the plan for this quarter.",
  marissa:"Ask me about team updates or shared files.",
  stephanieb:"Ask me about design, the brand look or what I'm working on."
};
function isPrivate(s, words){
  for (var i = 0; i < PRIVATE.length; i++) {
    var kw = PRIVATE[i];
    if (s.indexOf(" " + kw + " ") >= 0) return true;
    if (FUZZY_PRIVATE.indexOf(kw) >= 0) { for (var j = 0; j < words.length; j++) if (words[j].length >= 6 && lev(words[j], kw) <= 1) return true; }
  }
  /* opinions about a named colleague */
  if (personIn(s) && / (think|like|feel|opinion|nice|mean|good boss|bad boss|annoying|lazy|rude|friendly with|get along) /.test(s)) return true;
  return false;
}
function converse(p, raw){
  var r = converseCore(p, raw);
  if (p.remote && p.camOff && !p.camOffSaid && r.intent !== "private") { r.text = "Camera's off for a bit, I'm still here! " + r.text; p.camOffSaid = true; }
  return r;
}
function converseCore(p, raw){
  var s = norm(raw), words = s.trim().split(" "), t = WT(), prof = PROFILE[p.id];
  if (isPrivate(s, words)) {
    return { text:fresh(p, ["Let's keep it to work stuff! ", "I keep personal things out of the office. ", "That's not something I talk about at work. ", "Ha, let's stick to work. "]) + WORK_NUDGE[p.id], intent:"private", reason:"I keep chats here about work" };
  }
  var last = p.mem[p.mem.length - 1];
  var name = p.name, P = prof.pron;
  /* the systems we all live in */
  if (/ plytix /.test(s) && !PLYTIX_TEAM[p.id]) return { text:fresh(p, [
    "Plytix is Luis, Debbie and Stephanie. Ask any of them, they know it inside out.",
    "Not my area! For Plytix, go to Luis, Debbie or Stephanie.",
    "Ha, I don't touch Plytix. Luis, Debbie or Stephanie can help you."]), intent:"topic", reason:"Plytix is Luis, Debbie and Stephanie's" };
  if (/ plytix /.test(s)) return { text:fresh(p, [
    p.id === "luis" ? "Plytix is where every product starts: titles, specs, images. It syncs to CommerceTools and from there to the three websites." : "Plytix is where all our product info lives. Titles, specs, images, all of it starts there.",
    "Plytix? We all live in it. Fix it there first, then the websites follow.",
    "Honestly, half my day is Plytix. If a product looks wrong on the site, the answer is usually in Plytix."]), intent:"topic", reason:"it is where everything starts" };
  if (/ (commercetools|commerce tools|commercetool) /.test(s)) return { text:fresh(p, [
    "CommerceTools sits between Plytix and the websites. Products come back from the sync disabled, so someone has to switch them on.",
    "CommerceTools is the bridge. Plytix feeds it every night, then the websites read from it.",
    "If something is in Plytix but not on the site, CommerceTools is the first place to look."]), intent:"topic", reason:"" };
  if (/ asana /.test(s)) return { text:(["stephanie", "debbie", "olivia", "luis"].indexOf(p.id) >= 0 ? fresh(p, ["Asana is how we keep track of everything. If it's not in Asana, it didn't happen.", "I check Asana first thing every morning.", "My Asana list is long this week, but it's moving."]) : "Asana? That's more the product team's thing, I hear about it all day though."), intent:"topic", reason:"" };
  if (/ (pumpkins?|trophy|contest|first place|1st place|carousel) /.test(s)) {
    return { text:fresh(p, ["It went great, we won first place! The trophy is on the shelf on the left wall, the ghosts actually spin.", "First place! Our striped carousel pumpkin is up on the shelf by the window. Go take a look.", "We took first place in the pumpkin contest. Bats, ghosts, the whole thing. It's on the shelf on the left wall."]), intent:"pumpkin", reason:"we earned that trophy" };
  }
  if (SZ && / (trick or treat|happy halloween|candy|costume|happy holidays|merry christmas|cookies) /.test(s)) {
    return { text:SEASON === "halloween" ? fresh(p, ["Treat! The candy bowl is on the empty desk by the entrance.", "Happy Halloween! Take a candy from the bowl by the entrance.", "Trick or treat! The good chocolate goes fast, check the empty desk."]) : fresh(p, ["Happy holidays! The tree by the logo wall turned out great.", "Happy holidays! Have you seen the lights by the windows?", "Happy holidays! Secret Santa is coming up, are you in?", "Merry Christmas! Grab a candy cane, they are by the tree."]), intent:"season", reason:"it is that time of year" };
  }

  /* away: offer to take a message */
  if (p.walker && (p.state === "away" || (p.trip && p.trip.kind === "meeting" && !p.trip.back))) {
    if (last && last.intent === "away" && !/^ (hi|hello|hey|where|ok|okay|no|nope|never mind) /.test(s)) {
      p.messages.push(raw);
      return { text:"Got it. I'll pass that to " + name + " as soon as " + P + " is back.", intent:"msg", reason:"" , system:true };
    }
    return { text:name + " is in a meeting, try again later. Want to leave a message? Just type it here.", intent:"away", reason:"", system:true };
  }

  /* score intents and topic knowledge */
  var best = { id:"", s:0 };
  INTENTS.forEach(function(it){
    var sc = 0;
    it.k.forEach(function(kw){ sc = Math.max(sc, phraseScore(s, words, kw)); });
    if (it.id === "where" && !personIn(s)) sc = 0;
    if (it.id === "why" && words.length > 4) sc *= 0.5;
    if (sc > best.s) best = { id:it.id, s:sc };
  });
  var topic = null, ts = 0;
  KB[p.id].qa.forEach(function(e){
    var sc = 0;
    e.k.forEach(function(kw){ sc += phraseScore(s, words, kw); });
    if (sc > ts) { ts = sc; topic = e; }
  });
  var deep = p.id === "luis" && p.typeOn && p.needs.focus > 0.6 && p.state === "sit";
  var pre = deep && R() < 0.7 ? fresh(p, ["Headphones off for a sec. ","Okay, quick one. ","Mm? Sure. "]) : "";

  /* someone else on the team knows this better: point there */
  var other = null, os = 0;
  ALL.forEach(function(q){
    if (q === p || q.remote || q.walker) return;
    KB[q.id].qa.forEach(function(e){ if (e.ref) return; var sc = 0; e.k.forEach(function(kw){ sc += phraseScore(s, words, kw); }); if (sc > os) { os = sc; other = q; } });
  });
  if (other && os >= 2 && os > ts && os >= best.s && !(p.id === "carla" && ts > 0)) {
    var side = other.side < 0 ? "left" : "right";
    return { text:pre + fresh(p, ["That's a question for " + other.name + ". " + cap(pr(other)) + " sits on the " + side + " side of the hallway, tap " + (pr(other) === "he" ? "him" : "her") + " and ask.", "Honestly, ask " + other.name + ", that is " + (pr(other) === "he" ? "his" : "her") + " area. " + cap(pr(other)) + " will know right away."]), intent:"refer", reason:other.name + " knows that much better than I do" };
  }
  if (topic && ts >= best.s) {
    var ans = topic.a;
    if (p.id === "debbie" && topic.k.indexOf("wattage") >= 0) {
      var mm = /(\d{2,5})\s*(sq|square|ft2)/.exec(s);
      if (mm) { var sq = +mm[1], wt = Math.max(500, Math.round(sq * 10 / 250) * 250); ans = "For about " + sq + " sq ft with standard 8 ft ceilings, plan on roughly " + wt + " W. That could be one heater or two smaller ones on opposite walls. Add more if the room is drafty or the ceiling is high."; }
    }
    return { text:pre + (p.mood.kind === "stressed" ? "Quick answer: " : "") + ans, intent:"topic", reason:"it is literally my job" };
  }
  var r;
  switch (best.id) {
    case "greet":
      if (p.remote) return { text:fresh(p, ["Hi everyone!","Hey! Can you hear me okay?","Hi! Waving at you through the screen."]), intent:"greet", reason:"" };
      return { text:pre + fresh(p, [
        p.mood.v > 0.3 ? "Hey! Good to see you." : "Hi.",
        "Hi there! " + (p.mood.v > 0 ? "What's up?" : "What do you need?"),
        "Hey. " + doingNow(p) + ", but go ahead."]), intent:"greet", reason:"" };
    case "bye": return { text:fresh(p, ["See you!","Bye! Come back anytime.","Later!","Talk soon."]), intent:"bye", reason:"" };
    case "thanks": return { text:fresh(p, ["Anytime!","Happy to help.","Of course.","No problem at all."]), intent:"thanks", reason:"" };
    case "how": r = howReply(p); var mem = recentMemo(p); return { text:pre + r.text + (mem && R() < 0.6 ? " " + mem : ""), intent:"how", reason:r.reason };
    case "day":
      r = howReply(p);
      var dayBits = p.walker ? (prof.traits.humour > 0.7 ? " " + prof.joke : " Lots of meetings, as usual.") : "";
      return { text:pre + r.text + dayBits, intent:"day", reason:r.reason };
    case "doing":
      var d = doingNow(p);
      return { text:pre + d + "." + (p.chatWith && R() < 0.5 ? " Talking shop, as usual." : ""), intent:"doing", reason:"it is the top thing on my list today" };
    case "busy":
      if (p.walker && p.cal && p.cal.next - t < 45) return { text:"I have a meeting in a minute, so make it quick.", intent:"busy", reason:"my next meeting starts any second" };
      var gb = goalNow(p);
      if (gb && gb.urg > 0.3) return { text:pre + "Kind of. " + gb.g.label + ", and it has to be done by " + fmtH(gb.g.due) + ".", intent:"busy", reason:"that deadline is close" };
      if (p.dnd > t) return { text:"Headphones were on for a reason, but go ahead. Quick one?", intent:"busy", reason:"I kept getting interrupted" };
      if (deep || (p.typeOn && p.needs.focus > 0.65)) return { text:pre + fresh(p, ["Pretty busy, deep in something. Can it wait a bit?","Kind of. " + doingNow(p) + "."]), intent:"busy", reason:"I am in the middle of " + doingNow(p).toLowerCase() };
      if (p.mood.kind === "stressed") return { text:"Honestly, yes. But go ahead.", intent:"busy", reason:p.moodWhy || "deadlines everywhere" };
      return { text:fresh(p, ["Not really, what's up?","I have a minute. Shoot.","For you? Never."]), intent:"busy", reason:"it is a calm moment for once" };
    case "coffee":
      var n = p.needs;
      if (drinkOf(p) === "tea" && !(p.trip && p.trip.kind === "coffee")) {
        if (n.coffee > 0.45 && p.state === "sit" && !p.chatWith && !PEOPLE.some(function(q){ return q.trip && q.trip.kind === "coffee"; })) { p.pendingCoffee = t + 2.5; return { text:fresh(p, ["No coffee for me, I'm a tea person. I'll go make a tea now.","No coffee for me, I'm a tea person. A tea sounds perfect, heading there now."]), intent:"coffee", reason:"tea is my thing" }; }
        return { text:fresh(p, ["No coffee for me, I'm a tea person. I'll grab a tea later.","No coffee for me, I'm a tea person. Thanks though!"]), intent:"coffee", reason:"tea is my thing" };
      }
      if (p.trip && p.trip.kind === "coffee") return { text:"Already on it, I'm getting one right now.", intent:"coffee", reason:"I needed it" };
      if (n.coffee > 0.5 || p.mood.kind === "tired") {
        var canGo = p.state === "sit" && !p.chatWith && !PEOPLE.some(function(q){ return q.trip && q.trip.kind === "coffee"; });
        if (canGo) p.pendingCoffee = t + 2.5;
        return { text:fresh(p, ["Yes please! I was just thinking about it.","Oh, you read my mind. Heading there now.","Absolutely. Coffee first, then everything else."]), intent:"coffee", reason:"I have not had one in a while" };
      }
      if (n.focus > 0.65 && p.typeOn) return { text:"Thanks, but I'm in the middle of something. Maybe later.", intent:"coffee", reason:"I want to finish this first" };
      return { text:fresh(p, ["I'm good for now, thanks!","Just had one, but thank you.","Maybe later, thanks."]), intent:"coffee", reason:"I had one not long ago" };
    case "where":
      var q = personIn(s);
      if (q === p) return { text:"Right here!", intent:"where", reason:"" };
      return { text:locate(q), intent:"where", reason:"" };
    case "why":
      if (last && last.reason) return { text:fresh(p, ["Well, ","Honestly, ","Mostly because "]) + last.reason + ".", intent:"why", reason:"" };
      return { text:"Why what? Ask me anything.", intent:"why", reason:"" };
    case "weather":
      var wnow = WX.text ? "Right now it's " + WX.text.toLowerCase().replace("clear", "clear skies") + " out there. " : "";
      return { text:wnow + moodTone(p, smallTalk(p, best.id)), intent:best.id, reason:"" };
    case "weekend": case "lunch":
      return { text:moodTone(p, smallTalk(p, best.id)), intent:best.id, reason:"" };
    case "joke": return { text:prof.joke, intent:"joke", reason:"it is the running joke around here" };
    case "time":
      var hh = DAY.d.getHours(), mm2 = DAY.d.getMinutes(), tt = (hh % 12 || 12) + ":" + (mm2 < 10 ? "0" : "") + mm2 + (hh < 12 ? " am" : " pm");
      return { text:"It's " + tt + " on a " + DAY.wdName + ". " + (DAY.homeSoon ? "Almost home time!" : DAY.key === "early" || DAY.key === "morning" ? "Way too early, if you ask me." : DAY.key === "lunch" ? "Lunch time, finally." : DAY.key === "slump" ? "Peak slump hour." : "Still a good chunk of the day left."), intent:"time", reason:"" };
    case "home":
      var left = 17 - DAY.h;
      if (left <= 0) return { text:fresh(p, ["I should have left already, honestly.", "Just wrapping one thing and I'm out."]), intent:"home", reason:"one more thing always shows up" };
      if (left < 0.75) return { text:fresh(p, ["Any minute now!", "Soon. Very soon.", "Bag is basically packed."]), intent:"home", reason:"it is almost five" };
      return { text:"Around five. " + (left < 2 ? "Not long now." : Math.round(left) + " hours to go, but who's counting?"), intent:"home", reason:"" };
    case "news":
      var ev = OFFICE_EV.filter(function(e){ return t - e.t < 600; }).pop();
      if (ev) {
        var en = ev.p === p ? "I" : ev.p.name, mins = Math.max(1, Math.round((t - ev.t) / 60)), ago = mins < 2 ? "a minute ago" : mins + " minutes ago";
        var what = ev.kind === "spill" ? en + " spilled " + (ev.p === p ? "my " : "a ") + drinkOf(ev.p) + " " + ago + ". Desk survived, mostly."
          : ev.kind === "cat" ? "A cat crashed " + (ev.p === p ? "my" : ev.p.name + "'s") + " call " + ago + ". Best moment of the day."
          : ev.kind === "chair" ? en + " almost fell off a chair " + ago + ". Great save though."
          : ev.kind === "book" ? "The shelf dropped a book again, " + ago + "."
          : ev.kind === "guest" ? ev.p.name + " came by " + ago + "."
          : ev.kind === "coffee" ? en + " made a coffee run " + ago + "."
          : ev.kind === "longmeeting" ? en + " just got out of a really long meeting."
          : en + " just got back from a meeting.";
        return { text:what, intent:"news", reason:"" };
      }
      var mine = TEAM_TOPICS.filter(function(x){ return x.own === p.id && x.mode === "tell"; }), tp = (mine.length ? choose(mine) : choose(TEAM_TOPICS)).L;
      return { text:"Quiet so far. " + tp[0], intent:"news", reason:"" };
    case "week":
      return { text:DAY.wd === 1 ? "It's Monday. Ask me again on Thursday." : DAY.fri ? "Friday! The best kind of week is the one that's ending." : DAY.load > 1.15 ? "Long. This week feels like two weeks." : "Not bad, actually. Steady.", intent:"week", reason:DAY.load > 1.15 ? "it has been a heavy week" : "" };
    case "team":
      var own = TEAM_TOPICS.filter(function(x){ return x.own === p.id && x.mode === "tell"; }), tq = own.length ? choose(own).L : null;
      if (!tq) { var ot = choose(TEAM_TOPICS.filter(function(x){ return x.mode === "tell"; })); return { text:"From what I hear, " + BY[ot.own].name + " is busy with this one: " + ot.L[0], intent:"team", reason:"" }; }
      return { text:fresh(p, ["Lots going on. ", "Where do I start? ", "Busy month. "]) + tq[0] + " " + tq[1], intent:"team", reason:"" };
    case "opinion":
      var oq = personIn(s);
      if (oq && oq !== p) return { text:oq.name + "? " + fresh(p, ["Great to work with.", "One of my favorite people here.", "Always has my back."]) + (PROFILE[oq.id] ? " Loves " + PROFILE[oq.id].likes + "." : ""), intent:"opinion", reason:"" };
      if (oq === p) return { text:"Me? I'm biased, but pretty great.", intent:"opinion", reason:"" };
      break;
    case "fav":
      return { text:"The best part? " + cap(prof.likes) + ". The worst? " + cap(prof.dislikes) + ".", intent:"fav", reason:"" };
    case "help":
      return { text:fresh(p, ["Sure, what do you need? ", "Happy to. ", "Of course. "]) + "I'm your person for " + p.topics.toLowerCase() + ".", intent:"help", reason:"" };
    case "xmas":
      if (SEASON !== "christmas") return { text:"It's not even the season yet! Ask me again in a few weeks.", intent:"xmas", reason:"" };
      return { text:fresh(p, ["I love the decorations this year. The stockings are my favorite.", "Secret Santa? I'm in. I already have ideas.", "I haven't started my shopping. Don't tell anyone.", "The tree by the entrance is the best one yet.", "Ugly sweater day is my Super Bowl."]), intent:"xmas", reason:"" };
    case "who": return { text:"I'm " + name + ", " + p.role.toLowerCase() + ". " + p.personality, intent:"who", reason:"" };
    case "mood": r = howReply(p); return { text:r.text, intent:"how", reason:r.reason };
  }
  return { text:pre + fresh(p, [KB[p.id].fallback, "Hmm, not sure about that one. Ask me about " + p.topics.toLowerCase() + ", what's new, or how my day is going.", "Good question, no idea! Try me on " + p.topics.toLowerCase() + "."]), intent:"fallback", reason:"" };
}
ALL.forEach(function(p){ p.mem = []; p.used = []; p.messages = []; p.log = []; rollMood(p); });


/* ---------- UI ---------- */
var chipsEl = document.getElementById("chips"), labelsEl = document.getElementById("labels");
var card = document.getElementById("card"), hint = document.getElementById("hint");
var cName = document.getElementById("cName"), cRole = document.getElementById("cRole"), cStatus = document.getElementById("cStatus"), cPers = document.getElementById("cPers"), cTopics = document.getElementById("cTopics"), cAvatar = document.getElementById("cAvatar");
var ptile = document.getElementById("ptile"), pview = document.getElementById("pview"), pName = document.getElementById("pName"), pMood = document.getElementById("pMood");
var pcam = new T.PerspectiveCamera(28, 0.8, 0.05, 40), pHead = new V3(), pDir = new V3();
/* live close-up of the person you are chatting with, drawn into a scissor viewport behind the tile */
function renderPortrait(){
  var p = focus;
  var r = pview.getBoundingClientRect(), c = canvas.getBoundingClientRect();
  var w = r.width, h = r.height;
  if (w < 20 || h < 20) return;
  var away = (!p.remote && !p.root.visible) || (p.remote && p.camOff);
  if (pview.dataset.away !== (away ? "1" : "0")) pview.dataset.away = away ? "1" : "0";
  var tk = p.trip && p.trip.kind;
  var msg = p.remote ? "Camera off" : tk === "coffee" ? "Getting a " + drinkOf(p) : tk === "lunch" ? "Out for lunch"
    : oooToday(p) ? "Out of office" : wfhToday(p) ? "Working from home" : (tk === "home" || homeNow(p) || p.state === "gone") ? "Not in the office" : "In a meeting";
  if (pview.dataset.msg !== msg) pview.dataset.msg = msg;
  if (away) return;
  pcam.aspect = w / h; pcam.updateProjectionMatrix();
  var sc = scene;
  if (p.remote) { sc = p.rs; pcam.position.set(0, 1.26, 1.25); pcam.lookAt(0, 1.12, 0); }
  else {
    p.head.getWorldPosition(pHead);
    /* film the face: from the front when seated (between them and the monitors), otherwise from the viewer's side */
    var seated = p.state === "sit", dd = window.__voPDist || (seated ? 0.66 : 1.15);
    if (seated && p.face) {
      p.face.mouth.getWorldPosition(pDir); pDir.sub(pHead); pDir.y = 0;
      if (pDir.lengthSq() < 1e-6) pDir.set(camDir.x, 0, camDir.z);
      pDir.normalize();
      if (window.__voPYaw) pDir.applyAxisAngle(UP, window.__voPYaw);
    } else if (seated) {
      /* the scanned models have no face rig to aim at: film from the way the chair faces */
      var hy = (p.heading || 0) + (p.swivel || 0);
      pDir.set(Math.sin(hy), 0, Math.cos(hy));
    } else pDir.set(camDir.x, 0, camDir.z).normalize();
    if (pcam.fov !== (seated ? 42 : 28)) pcam.fov = seated ? 42 : 28;
    pcam.position.set(pHead.x + pDir.x * dd, pHead.y + 0.12 - (window.__voPDrop || 0), pHead.z + pDir.z * dd);
    pcam.lookAt(pHead.x, pHead.y - 0.02 - (window.__voPDrop || 0), pHead.z);
  }
  var x = r.left - c.left, y = c.bottom - r.bottom;
  renderer.setScissorTest(true);
  renderer.setViewport(x, y, w, h); renderer.setScissor(x, y, w, h);
  renderer.render(sc, pcam);
  renderer.setScissorTest(false);
  renderer.setViewport(0, 0, c.width, c.height);
}
var cMood = document.getElementById("cMood"), askH = document.getElementById("askH"), logEl = document.getElementById("log"), suggEl = document.getElementById("sugg"), askForm = document.getElementById("askForm"), askIn = document.getElementById("askIn");

ALL.forEach(function(p){
  var b = document.createElement("button");
  b.type = "button"; b.className = "chip"; b.style.setProperty("--c", p.dot || p.shirt);
  b.setAttribute("aria-pressed", "false");
  b.innerHTML = '<span class="d"></span><span class="lbl">' + p.name + '</span>';
  b.title = p.fullName || p.name;
  b.addEventListener("click", function(){ focus === p ? clearFocus() : focusOn(p); });
  chipsEl.appendChild(b); p.chip = b;
  var tag = document.createElement("button");
  tag.type = "button"; tag.className = "tag"; tag.style.setProperty("--c", p.dot || p.shirt);
  tag.setAttribute("aria-label", "Open " + p.name);
  tag.innerHTML = '<span class="bubble" aria-hidden="true"></span><span class="n"><i></i>' + p.name + '</span><span class="st"></span>';
  tag.addEventListener("click", function(){ focusOn(p); });
  labelsEl.appendChild(tag); p.tag = tag; p.tagSt = tag.querySelector(".st"); p.tagText = "";
  p.bubble = tag.querySelector(".bubble"); p.bubbleOn = false; p.tagW = 0; p.tagH = 0;
});

function renderLog(p){
  logEl.innerHTML = "";
  p.log.forEach(function(m){
    var d = document.createElement("div");
    d.className = "msg " + m.who + (m.typing ? " typing" : "");
    if (m.typing) d.innerHTML = "<i></i><i></i><i></i>"; else d.textContent = m.text;
    logEl.appendChild(d);
  });
  logEl.hidden = p.log.length === 0;
  logEl.scrollTop = logEl.scrollHeight;
}
function renderSugg(p){
  suggEl.innerHTML = "";
  ["How are you?", "What are you doing?", "Want a coffee?"].concat(KB[p.id].qa.slice(0, 3).map(function(e){ return e.q; })).forEach(function(q){
    var b = document.createElement("button");
    b.type = "button"; b.className = "q"; b.textContent = q;
    b.addEventListener("click", function(){ ask(p, q); });
    suggEl.appendChild(b);
  });
}
var SESSION_ID = R().toString(36).slice(2, 8);
function ask(p, text){
  text = text.trim();
  if (!text) return;
  p.log.push({ who:"me", text:text });
  var typing = { who:"them", typing:true };
  p.log.push(typing);
  if (focus === p) renderLog(p);
  var res = converse(p, text), reply = res.text;
  /* asked before? they notice. Remembered across visits, per person */
  var norm = text.toLowerCase().replace(/[^a-z0-9 ]/g, "").replace(/\s+/g, " ").trim(), today = dayKey(), past = [];
  try { past = JSON.parse(localStorage.getItem("vo.asked." + p.id) || "[]"); } catch (e) {}
  var seen = past.filter(function(x){ return x.q === norm; })[0];
  if (seen && !res.system && norm.length > 3) {
    var ago = seen.d === today ? (seen.s === SESSION_ID && performance.now() / 1000 - (seen.t || 0) < 600 ? "a minute ago" : "earlier today") : "the other day";
    reply = choose(["You asked me that " + ago + "! ", "Déjà vu! You asked me that " + ago + ". ", "Ha, you asked me that " + ago + ". "]) + reply;
  }
  past = past.filter(function(x){ return x.q !== norm; }); past.push({ q:norm, d:today, t:performance.now() / 1000, s:SESSION_ID }); past = past.slice(-40);
  try { localStorage.setItem("vo.asked." + p.id, JSON.stringify(past)); } catch (e) {}
  /* the side panel only: the conversation never reaches the shared world (the avatar does not react, and nobody
     repeats it later), since every viewer must see the same office */
  p.mem.push({ q:text, intent:res.intent, reason:res.reason }); if (p.mem.length > 3) p.mem.shift();
  var delay = 650 + R() * 650 + Math.min(900, reply.length * 6);
  setTimeout(function(){
    var i = p.log.indexOf(typing);
    if (i >= 0) p.log.splice(i, 1, { who:"them", text:reply });
    if (focus === p) renderLog(p);
  }, delay);
}
askForm.addEventListener("submit", function(e){
  e.preventDefault();
  if (!focus) return;
  ask(focus, askIn.value);
  askIn.value = "";
});

function focusOn(p){
  if (p && p.guest) return;
  focus = p;
  lastInteract = performance.now() / 1000;
  goal.r = aspect < 0.9 ? Math.max(2.6, 1.9 / aspect) : 2.7;
  ALL.forEach(function(q){ q.chip.setAttribute("aria-pressed", q === p ? "true" : "false"); q.tag.classList.toggle("on", q === p); });
  cName.textContent = p.fullName || p.name; cRole.textContent = p.role;
  cMood.textContent = MOODS[p.mood.kind].e + " " + MOODS[p.mood.kind].label;
  cPers.textContent = p.personality;
  cAvatar.textContent = p.name.charAt(0); cAvatar.style.setProperty("--c", p.dot || p.shirt);
  cStatus.textContent = p.statusNow || p.status || "";
  askH.textContent = "Ask " + p.name;
  askIn.placeholder = "Ask " + p.name + " something";
  renderLog(p); renderSugg(p); wardRender(p); emoteRender(p);
  card.hidden = false;
  ptile.hidden = false; pName.textContent = p.fullName || p.name;
  p.chip.scrollIntoView({ block:"nearest", inline:"nearest" });
}
function clearFocus(){
  focus = null;
  ALL.forEach(function(q){ q.chip.setAttribute("aria-pressed", "false"); q.tag.classList.remove("on"); });
  card.hidden = true;
  ptile.hidden = true;
  defaultGoal();
}
document.getElementById("reset").addEventListener("click", clearFocus);
document.getElementById("sound").addEventListener("click", function(){
  /* plain toggle: on plays the murmur, off stops it right away */
  var bg = ambientBg();
  if (AMB.on && bg.paused && !bg.dataset.played) AMB.on = true; /* never started yet (no click so far): this click starts it */
  else AMB.on = !AMB.on;
  ambientCtx();
  if (AMB.on) { var bgp = bg.play(); if (bgp && bgp.catch) bgp.catch(function(){}); }
  else { bg.pause(); AMB.bgVol = 0; bg.volume = 0; }
  soundBtnState();
});
function soundBtnState(){
  var b = document.getElementById("sound");
  b.setAttribute("aria-pressed", AMB.on ? "true" : "false");
  b.classList.toggle("muted", !AMB.on);
  b.querySelector("span").textContent = AMB.on ? "Sound on" : "Sound off";
}
soundBtnState();
var collapseBtn = document.getElementById("collapse");
if (collapseBtn) collapseBtn.addEventListener("click", function(){
  var mini = document.body.classList.toggle("mini");
  collapseBtn.setAttribute("aria-expanded", mini ? "false" : "true");
  collapseBtn.setAttribute("aria-label", mini ? "Expand sidebar" : "Collapse sidebar");
});
document.getElementById("cClose").addEventListener("click", clearFocus);
window.addEventListener("keydown", function(e){ if (e.key === "Escape" && document.activeElement !== askIn) clearFocus(); });

/* ---------- pointer orbit ---------- */
var pointers = new Map(), dragDist = 0, pinch0 = 0, r0 = 0;
function pdist(){ var a = Array.from(pointers.values()); return Math.hypot(a[0].x - a[1].x, a[0].y - a[1].y) || 1; }
canvas.addEventListener("pointerdown", function(e){
  try { canvas.setPointerCapture(e.pointerId); } catch (err) {}
  pointers.set(e.pointerId, { x:e.clientX, y:e.clientY });
  if (pointers.size === 1) dragDist = 0;
  if (pointers.size === 2) { pinch0 = pdist(); r0 = goal.r; dragDist += 100; }
  dragging = true; stage.classList.add("dragging");
  lastInteract = performance.now() / 1000;
});
canvas.addEventListener("pointermove", function(e){
  var pt = pointers.get(e.pointerId);
  if (!pt) return;
  var dx = e.clientX - pt.x, dy = e.clientY - pt.y;
  pt.x = e.clientX; pt.y = e.clientY;
  if (pointers.size === 1) {
    goal.th -= dx * 0.0065;
    goal.ph = clamp(goal.ph - dy * 0.004, 0.5, 1.3);
    dragDist += Math.abs(dx) + Math.abs(dy);
  } else if (pointers.size === 2) {
    goal.r = clamp(r0 * pinch0 / pdist(), 1.8, 34);
  }
  lastInteract = performance.now() / 1000;
});
function endPointer(e){
  if (!pointers.has(e.pointerId)) return;
  var wasSingle = pointers.size === 1;
  pointers.delete(e.pointerId);
  if (e.type === "pointerup" && wasSingle && dragDist < 7) pick(e);
  if (pointers.size === 0) { dragging = false; stage.classList.remove("dragging"); }
}
canvas.addEventListener("pointerup", endPointer);
canvas.addEventListener("pointercancel", endPointer);
canvas.addEventListener("wheel", function(e){
  e.preventDefault();
  goal.r = clamp(goal.r * Math.exp(e.deltaY * 0.0012), 1.8, 34);
  lastInteract = performance.now() / 1000;
}, { passive:false });

var ray = new T.Raycaster(), ndc = new T.Vector2();
var petEl = document.getElementById("petcard");
/* the office pets: Pixel (Debbie's cat), Finn and Nina (Erica's dogs) */
var PETS = {
  pixel:{ no:"0001", img:"img/pixel.jpg", name:"Pixel", role:"Debbie's cat", rows:[["Department", "Naps and quality control"], ["Desk", "Debbie's, the free end"], ["Known for", "Knocking things off desks"], ["Access", "Every room, no badge needed"]] },
  finn:{ no:"0002", img:"img/finn.jpg", name:"Finn", role:"Erica's dog", rows:[["Breed", "German Shorthaired Pointer"], ["Department", "Office security"], ["Desk", "Next to Erica's, the big bed"], ["Known for", "Keeping an eye on Pixel"], ["Access", "Wherever Erica goes"]] },
  nina:{ no:"0003", img:"img/nina.jpg", name:"Nina", role:"Erica's dog", rows:[["Breed", "German Shorthaired Pointer"], ["Department", "Welcome committee"], ["Desk", "Next to Erica's, the small bed"], ["Known for", "Sleeping through every meeting"], ["Access", "Wherever Erica goes"]] }
};
function goatCard(){
  var L = goatLeader(), who = L ? (BY[L.id] ? BY[L.id].name : L.id) + ", " + L.n + " points" : "";
  PETS.goat = { tag:"The prize", no:"", img:"img/goat-trophy.jpg", name:"The GOAT Trophy", role:"Won by the missions champion 2026", wide:true, tall:true,
    rows:[["Champion 2026", who], ["Handed over", "Thursday, December 10, at the office"]] };
  petCard(true, "goat");
}
function petCard(on, id){
  if (on) {
    var P = PETS[id || "pixel"];
    petEl.classList.toggle("wide", !!P.wide);
    petEl.classList.toggle("tall", !!P.tall);
    var tg = petEl.querySelector(".pc-tag"); if (tg) tg.textContent = P.tag || "Office ID";
    document.getElementById("petNo").textContent = P.no ? "No. " + P.no : "";
    var ph = document.getElementById("petPhoto"); ph.src = P.img; ph.alt = P.name + ", " + P.role;
    document.getElementById("petName").textContent = P.name;
    document.getElementById("petRole").textContent = P.role;
    var dl = document.getElementById("petRows"); dl.textContent = "";
    P.rows.forEach(function(r){ var dt = document.createElement("dt"), dd = document.createElement("dd"); dt.textContent = r[0]; dd.textContent = r[1]; dl.appendChild(dt); dl.appendChild(dd); });
  }
  petEl.hidden = !on; if (on) document.getElementById("petClose").focus();
}
document.getElementById("petClose").addEventListener("click", function(){ petCard(false); });
window.addEventListener("keydown", function(e){ if (e.key === "Escape" && !petEl.hidden) petCard(false); });
/* ---------- Missions 2026: the tournament ended Dec 9 and the results were revealed Dec 10 at 9 am. Everything is
   frozen in data/final-2026.json (final table, missions-only points and the award slides, photos in img/awards/).
   What stays in the office: the "?" board, the final table and the wrap to watch again ---------- */
var FINAL = { slides:[], table:[], missionsOnly:[] };
var CH = { board:null, leaders:[] };
var FINAL_FIRST = fetch("data/final-2026.json").then(function(r){ return r.json(); }).then(function(d){
  FINAL = d; CH.leaders = d.table.length ? [d.table[0].id] : [];
  ALL.forEach(function(q){ if (q.tag) q.tag.classList.toggle("lead", CH.leaders.indexOf(q.id) >= 0); });
}).catch(function(){});
function el(tag, cls, txt){ var e = document.createElement(tag); if (cls) e.className = cls; if (txt !== undefined) e.textContent = txt; return e; }
function ptsTxt(n){ return n + (n === 1 ? " pt" : " pts"); }
function finalPerson(id){ return BY[id] || { id:id, name:id }; }
function chalScores(){ return FINAL.table.map(function(r){ return { p:finalPerson(r.id), n:r.n }; }); }
function awSeen(){ try { return localStorage.getItem("awards_wrap_seen_2026") === "1"; } catch (e) { return false; } }
function awMarkSeen(){ try { localStorage.setItem("awards_wrap_seen_2026", "1"); } catch (e) {} }
function awSender(x){ return BY[x.who] ? BY[x.who].name : x.who; }
function awInitials(p){ return (p.name || p.id).split(/\s+/).map(function(w){ return w.charAt(0); }).join("").slice(0, 2).toUpperCase(); }

/* ---------- the panel: the final table (only after you watched the wrap, so it stays a surprise) and the wrap button ---------- */
var chalEl = document.getElementById("chal");
function chalShow(on){
  chalEl.hidden = !on;
  if (on) { chalRender(); document.getElementById("chalClose").focus(); }
}
document.getElementById("chalClose").addEventListener("click", function(){ chalShow(false); });
window.addEventListener("keydown", function(e){ if (e.key === "Escape" && !chalEl.hidden) chalShow(false); });
function chalRender(){
  var Lf = document.getElementById("chalLeft"), B = document.getElementById("chalBody"), seen = awSeen();
  Lf.textContent = ""; B.textContent = "";
  /* left: the prize, click for the big photo */
  Lf.appendChild(el("h3", "sec", "The prize"));
  var gp = el("button", "goatprize"); gp.type = "button";
  var gim = el("img"); gim.src = "img/goat-trophy.jpg"; gim.alt = "The GOAT Trophy, a gold goat with a crown and sunglasses"; gp.appendChild(gim);
  var gtx = el("div"); gtx.appendChild(el("b", "", "The GOAT Trophy")); gtx.appendChild(el("span", "", "Handed over at the office on Thursday, Dec 10.")); gp.appendChild(gtx);
  gp.addEventListener("click", function(){ goatCard(); });
  Lf.appendChild(gp);
  /* right: the game is over, the wrap, and the table once you have seen it */
  var go0 = el("div", "ms gameover"); go0.appendChild(el("span", "go-conf", "🎉 🏆 🎊"));
  go0.appendChild(el("span", "ms-label", "Missions 2026 · Final standings"));
  go0.appendChild(el("p", "ms-title", "The game is over"));
  go0.appendChild(el("p", "ms-meta", seen ? "This is how we finished. Thanks for playing!" : "Watch the wrap to see the winners and the final table."));
  var wb = el("button", "go", seen ? "Watch the final wrap" : "Watch the results"); wb.type = "button";
  wb.addEventListener("click", function(){ chalShow(false); wrapShow(); }); go0.appendChild(wb);
  B.appendChild(go0);
  if (!seen) return;
  var tb = el("table", "final-tb"), hd = el("tr"); ["#", "Name", "Points"].forEach(function(h, i){ var th = el("th", "", h); if (i === 2) th.style.textAlign = "right"; hd.appendChild(th); });
  var th0 = el("thead"); th0.appendChild(hd); tb.appendChild(th0); var bd = el("tbody");
  chalScores().forEach(function(r, i){
    var tr = el("tr", i === 0 ? "lead crown champ" : "");
    tr.appendChild(el("td", "rk", i < 3 ? ["🥇", "🥈", "🥉"][i] : String(i + 1)));
    tr.appendChild(el("td", "", r.p.name)); tr.appendChild(el("td", "n", String(r.n))); bd.appendChild(tr);
  });
  tb.appendChild(bd); B.appendChild(tb);
}

/* ---------- the board on the wall ---------- */
function chalBoardDraw(){
  /* just a white panel with a question mark: whoever is curious clicks it */
  if (!CH.board || CH.board.drawn) return;
  var c = CH.board.c, g = CH.board.g, W = c.width, H = c.height;
  g.fillStyle = "#ffffff"; g.fillRect(0, 0, W, H);
  g.fillStyle = "#9aa1a9"; g.textAlign = "center"; g.textBaseline = "middle"; g.font = "800 170px " + FONT; g.fillText("?", W / 2, H / 2 + 10);
  g.textAlign = "left"; CH.board.drawn = true;
  CH.board.tex.needsUpdate = true;
}
(function(){
  var c = document.createElement("canvas"); c.width = 360; c.height = 240;
  var tex = new T.CanvasTexture(c); tex.colorSpace = T.SRGBColorSpace; tex.anisotropy = maxAniso;
  /* on the back wall, right under the Dimplex logo */
  var gr = new T.Group(); gr.position.set(0.82, 1.55, -3.995); scene.add(gr);
  var frame = add(G.box, M("#2b3038", { roughness:0.5 }), 0.27, 0.2, 0.02, 0, 0, 0, gr, false); frame.userData.dyn = true;
  var face = new T.Mesh(G.plane, new T.MeshBasicMaterial({ map:tex, toneMapped:false })); face.scale.set(0.24, 0.17, 1); face.position.z = 0.012; face.userData.dyn = true; gr.add(face);
  /* the board is small on purpose; the click target around it is bigger so a finger on a phone can hit it */
  var hitM = new T.Mesh(G.plane, new T.MeshBasicMaterial({ visible:false })); hitM.scale.set(0.55, 0.42, 1); hitM.position.z = 0.02; gr.add(hitM);
  CH.board = { c:c, g:c.getContext("2d"), tex:tex, hit:hitM };
  chalBoardDraw();
})();
/* ---------- the reveal: full screen, story style. One slide per award, the final table at the end ---------- */
var WRAP = { el:null, i:0, slides:[], timer:null, paused:false, music:null, muted:false };
/* background music for the reveal: drop the song in audio/awards.mp3. If the file is not there it just plays silent */
function wrapMusic(on){
  var a = WRAP.music;
  if (on) {
    if (!a) { a = WRAP.music = new Audio("audio/awards.mp3"); a.loop = true; a.preload = "auto"; }
    a.muted = WRAP.muted; a.volume = 0; a.currentTime = 0;
    var p = a.play(); if (p && p.catch) p.catch(function(){});
    var t0 = performance.now(); (function up(){ var k = Math.min(1, (performance.now() - t0) / 1500); a.volume = 0.6 * k; if (k < 1 && WRAP.el) requestAnimationFrame(up); })();
  } else if (a) {
    var v0 = a.volume, t1 = performance.now(); (function down(){ var k = Math.min(1, (performance.now() - t1) / 600); a.volume = v0 * (1 - k); if (k < 1) requestAnimationFrame(down); else a.pause(); })();
  }
}
function wrapBuild(){ return JSON.parse(JSON.stringify(FINAL.slides)); }
function wrapShow(){
  if (WRAP.el) WRAP.el.remove();
  WRAP.slides = wrapBuild(); WRAP.i = 0;
  var o = el("div", "wrap"); o.setAttribute("role", "dialog"); o.setAttribute("aria-label", "Awards 2026 results");
  var bars = el("div", "wr-bars"); WRAP.slides.forEach(function(){ var b = el("i"); b.appendChild(el("b")); bars.appendChild(b); }); o.appendChild(bars);
  var x = el("button", "wr-x", "×"); x.type = "button"; x.setAttribute("aria-label", "Close"); x.addEventListener("click", function(e){ e.stopPropagation(); wrapClose(); }); o.appendChild(x);
  var mu = el("button", "wr-x wr-mute", WRAP.muted ? "Sound off" : "Sound on"); mu.type = "button"; mu.setAttribute("aria-pressed", WRAP.muted ? "false" : "true");
  mu.addEventListener("click", function(e){ e.stopPropagation(); WRAP.muted = !WRAP.muted; if (WRAP.music) WRAP.music.muted = WRAP.muted; Object.keys(WRAP_SFX).forEach(function(k){ WRAP_SFX[k].muted = WRAP.muted; }); mu.textContent = WRAP.muted ? "Sound off" : "Sound on"; mu.setAttribute("aria-pressed", WRAP.muted ? "false" : "true"); });
  o.appendChild(mu);
  o.appendChild(el("div", "wr-stage"));
  /* tap the right side for the next one, the left side to go back */
  o.addEventListener("click", function(e){ if (e.target.closest(".wr-x")) return; var r = o.getBoundingClientRect(); wrapGo(e.clientX - r.left < r.width * 0.3 ? -1 : 1); });
  document.body.appendChild(o); WRAP.el = o;
  ["drumroll", "yay"].forEach(function(k){ if (!WRAP_SFX[k]) { WRAP_SFX[k] = new Audio("audio/" + k + ".mp3"); WRAP_SFX[k].preload = "auto"; WRAP_SFX[k].load(); } });
  wrapMusic(true); wrapRender();
}
/* the winner's face on the coin: one photo per person, chosen by Luis (img/coin/<id>.jpg). Without one, the initials */
var AW_FACES = {};
/* sound effects for the champion (Luis, 9 Dec): a drum roll while the coin spins (its crash lands on the hit at 3.55 s),
   then kids cheering when the name appears. They follow the Sound on / off button; the music, if any, ducks under them */
var WRAP_SFX = {};
function wrapSfx(name, delay){
  var a = WRAP_SFX[name]; if (!a) { a = WRAP_SFX[name] = new Audio("audio/" + name + ".mp3"); a.preload = "auto"; }
  var id = setTimeout(function(){ if (!WRAP.el) return; a.muted = WRAP.muted; a.volume = 1; a.currentTime = 0; var p = a.play(); if (p && p.catch) p.catch(function(){}); }, delay || 0);
  (WRAP.sfxT = WRAP.sfxT || []).push(id);
}
function wrapSfxStop(){ (WRAP.sfxT || []).forEach(clearTimeout); WRAP.sfxT = []; Object.keys(WRAP_SFX).forEach(function(k){ WRAP_SFX[k].pause(); }); }
function wrapChampion(r, then){
  /* three beats: suspense (the coin spins faster and faster, light rays, a teaser line), the hit (flash, shock ring,
     confetti bursting out, the coin slams down on the winner), then the name and the points counting up */
  var q = r.p, ov = el("div", "wr-champion"), T0 = 3.6;
  ov.appendChild(el("div", "wr-rays"));
  ov.appendChild(el("p", "wr-tease", "And the GOAT Trophy goes to..."));
  var coin = el("div", "wr-coin"), bob = el("div", "wr-coin-bob"), inner = el("div", "wr-coin-in");
  var back = el("div", "wr-coin-face wr-coin-back"); back.appendChild(el("span", "", "?")); inner.appendChild(back);
  var front = el("div", "wr-coin-face wr-coin-front");
  if (AW_FACES[q.id]) { var fim = el("img"); fim.src = AW_FACES[q.id]; fim.alt = q.name; front.appendChild(fim); } else front.appendChild(el("span", "", awInitials(q)));
  inner.appendChild(front);
  bob.appendChild(inner); coin.appendChild(bob); coin.appendChild(el("i", "wr-ring")); ov.appendChild(coin);
  /* confetti: a burst from the coin, then a slow rain */
  var conf = el("div", "wr-confetti"), cols = ["#e31837", "#f4c84a", "#ffffff", "#2a9d8f", "#3d6fb0", "#d4a72c", "#f0364f"];
  /* Luis, 9 Dec: lots more confetti. Three bursts from the coin (on the hit and two more), then a long heavy rain */
  for (var i = 0; i < 240; i++) {
    var c = el("i", "burst"), a = Math.random() * Math.PI * 2, d = 30 + Math.random() * 55;
    c.style.background = cols[i % cols.length]; c.style.animationDelay = (T0 + (i < 120 ? 0 : i < 180 ? 0.9 : 1.8) + Math.random() * 0.2) + "s";
    c.style.setProperty("--bx", Math.cos(a) * d + "vw"); c.style.setProperty("--by", Math.sin(a) * d * 0.7 - 10 + "vh"); c.style.setProperty("--rz", (Math.random() * 1440 - 720) + "deg");
    if (i % 3 === 0) { c.style.width = "7px"; c.style.height = "15px"; }
    conf.appendChild(c);
  }
  for (var j = 0; j < 320; j++) {
    var f = el("i", "rain"); f.style.left = (Math.random() * 100) + "%"; f.style.background = cols[j % cols.length];
    f.style.animationDelay = (T0 + 0.2 + Math.random() * 6) + "s"; f.style.animationDuration = (3 + Math.random() * 2.5) + "s";
    f.style.setProperty("--dx", (Math.random() * 160 - 80) + "px"); f.style.setProperty("--rz", (Math.random() * 1080 - 540) + "deg");
    if (j % 3 === 0) { f.style.width = "7px"; f.style.height = "14px"; }
    conf.appendChild(f);
  }
  ov.appendChild(conf);
  ov.appendChild(el("div", "wr-flash"));
  ov.appendChild(el("p", "wr-kicker wr-champ-kick", "Champion 2026"));
  ov.appendChild(el("h1", "wr-champ-name", q.name));
  var pts = el("p", "wr-champ-pts"), num = el("b", "", "0"); pts.appendChild(num); pts.appendChild(document.createTextNode(" points")); ov.appendChild(pts);
  ov.appendChild(el("p", "wr-sub wr-champ-sub", "Winner of the GOAT Trophy"));
  var see = el("button", "wr-see", "See the final table"); see.type = "button";
  var done = false;
  function finish(){ if (done) return; done = true; clearTimeout(auto); ov.classList.add("out"); setTimeout(function(){ ov.remove(); if (then) then(); }, 500); }
  see.addEventListener("click", function(e){ e.stopPropagation(); finish(); });
  ov.appendChild(see);
  ov.addEventListener("click", function(e){ e.stopPropagation(); });
  WRAP.el.querySelector(".wr-stage").appendChild(ov);
  wrapSfx("drumroll", 0); wrapSfx("yay", (T0 + 0.35) * 1000);
  if (WRAP.music) { WRAP.music.volume = 0.15; setTimeout(function(){ if (WRAP.music && WRAP.el) WRAP.music.volume = 0.6; }, (T0 + 4) * 1000); }
  /* the points count up right after the hit */
  setTimeout(function(){ var t0 = performance.now(); (function tick(){ var k = Math.min(1, (performance.now() - t0) / 1600); num.textContent = Math.round(r.after * (1 - Math.pow(1 - k, 3))); if (k < 1 && WRAP.el) requestAnimationFrame(tick); })(); }, (T0 + 0.8) * 1000);
  /* if nobody taps, the table comes on its own */
  var auto = setTimeout(finish, (T0 + 8) * 1000);
}
function wrapClose(){ WRAP.closedAt = Date.now(); clearTimeout(WRAP.timer); wrapMusic(false); wrapSfxStop(); if (WRAP.el) WRAP.el.remove(); WRAP.el = null; if (!chalEl.hidden) chalRender(); }
function wrapGo(d){ var n = WRAP.i + d; if (n < 0) n = 0; if (n >= WRAP.slides.length) return; WRAP.i = n; wrapRender(); }
window.addEventListener("keydown", function(e){
  if (!WRAP.el) return;
  if (e.key === "Escape") { e.stopImmediatePropagation(); wrapClose(); }
  else if (e.key === "ArrowRight" || e.key === " ") { e.preventDefault(); wrapGo(1); }
  else if (e.key === "ArrowLeft") wrapGo(-1);
}, true);
function wrapRender(){
  clearTimeout(WRAP.timer);
  var s = WRAP.slides[WRAP.i], st = WRAP.el.querySelector(".wr-stage"), slide = el("div", "wr-slide wr-" + s.kind);
  Array.prototype.forEach.call(WRAP.el.querySelectorAll(".wr-bars i"), function(b, k){ b.className = k < WRAP.i ? "done" : k === WRAP.i ? "on" : ""; });
  var dur = 5200;
  if (s.kind === "intro") {
    slide.appendChild(el("p", "wr-kicker", "Dimplex Marketing · Missions 2026"));
    slide.appendChild(el("h1", "wr-big", "The Awards"));
    slide.appendChild(el("p", "wr-sub", WRAP.slides.filter(function(x){ return x.kind === "photo"; }).length + " photo awards, " + WRAP.slides.filter(function(x){ return x.kind === "player"; }).length + " player awards, and the final table."));
    slide.appendChild(el("p", "wr-hint", "Tap to continue"));
    dur = 4200;
  } else if (s.kind === "break") {
    slide.appendChild(el("p", "wr-kicker", "Part two"));
    slide.appendChild(el("h1", "wr-big", "The players"));
    slide.appendChild(el("p", "wr-sub", "Voted by the team."));
    dur = 3200;
  } else if (s.kind === "photo") {
    slide.appendChild(el("p", "wr-kicker", "Photo award"));
    slide.appendChild(el("h2", "wr-cat", s.c.name));
    var row = el("div", "wr-photos" + (s.w.length > 1 ? " multi" : ""));
    s.w.forEach(function(x, k){
      var f = el("figure", "wr-photo"); f.style.animationDelay = (1.1 + k * 0.25) + "s";
      var im = el("img"); im.src = x.img; im.alt = x.cap; f.appendChild(im);
      var fc = el("figcaption"); fc.appendChild(el("b", "", "Sent by " + awSender(x))); fc.appendChild(el("span", "", x.cap)); f.appendChild(fc);
      row.appendChild(f);
    });
    slide.appendChild(row);
    slide.appendChild(el("p", "wr-pts", "+" + ptsTxt(s.each) + (s.w.length > 1 ? " each · tie" : "")));
    dur = 6200;
  } else if (s.kind === "player") {
    slide.appendChild(el("p", "wr-kicker", "Player award"));
    slide.appendChild(el("h2", "wr-cat", s.c.name));
    var names = el("div", "wr-names");
    s.w.forEach(function(id, k){
      var q = BY[id], n = el("div", "wr-name"); n.style.animationDelay = (1.1 + k * 0.25) + "s";
      var av = el("i", "", awInitials(q || { id:id })); av.style.background = (q && q.shirt) || "#667"; n.appendChild(av);
      n.appendChild(el("b", "", q ? q.name : id)); names.appendChild(n);
    });
    slide.appendChild(names);
    slide.appendChild(el("p", "wr-pts", "+" + ptsTxt(s.each) + (s.w.length > 1 ? " each · tie" : "")));
    dur = 5200;
  } else if (s.kind === "final") {
    awMarkSeen();
    slide.appendChild(el("p", "wr-kicker", "Missions + awards"));
    slide.appendChild(el("h2", "wr-cat", "The final table"));
    /* Allyson and Marissa didn't play: they stay out of the animated table */
    var tot = {}; FINAL.table.forEach(function(r){ tot[r.id] = r.n; });
    var rows = FINAL.missionsOnly.filter(function(r){ return r.id !== "allyson" && r.id !== "marissa"; }).map(function(r){ return { p:finalPerson(r.id), before:r.n, add:(tot[r.id] || r.n) - r.n }; });
    rows.forEach(function(r){ r.after = r.before + r.add; });
    var by0 = rows.slice().sort(function(a, b){ return b.before - a.before; }), by1 = rows.slice().sort(function(a, b){ return b.after - a.after || a.p.name.localeCompare(b.p.name); });
    var H = Math.max(30, Math.min(46, Math.floor((window.innerHeight - 220) / Math.max(rows.length, 1)))), tb = el("div", "wr-table"); tb.style.height = rows.length * H + "px";
    var max = Math.max.apply(null, rows.map(function(r){ return r.after; }).concat([1]));
    by0.forEach(function(r, k){
      var line = el("div", "wr-row"); line.style.transform = "translateY(" + k * H + "px)";
      var rk = el("span", "rk", String(k + 1)), nm = el("span", "nm", r.p.name), tr = el("span", "tr"), bar = el("span", "bar"), num = el("span", "num", String(r.before)), plus = el("span", "plus", r.add ? "+" + r.add : "");
      bar.style.width = (r.before / max * 100) + "%"; tr.appendChild(bar);
      line.appendChild(rk); line.appendChild(nm); line.appendChild(tr); line.appendChild(num); line.appendChild(plus);
      tb.appendChild(line); r.line = line; r.rk = rk; r.bar = bar; r.num = num; r.plus = plus;
    });
    slide.appendChild(tb);
    var win = el("p", "wr-champ"); slide.appendChild(win);
    /* first the champion (coin, confetti, name, points), then the table: the award points land and the rows move */
    slide.classList.add("wr-hold");
    function runTable(){
    if (!WRAP.el || WRAP.slides[WRAP.i] !== s) return;
    slide.classList.remove("wr-hold");
    setTimeout(function(){ rows.forEach(function(r){ if (r.add) r.plus.classList.add("in"); }); }, 700);
    setTimeout(function(){
      rows.forEach(function(r){
        r.bar.style.width = (r.after / max * 100) + "%";
        var t0 = performance.now(); (function tick(){ var k = Math.min(1, (performance.now() - t0) / 1200); r.num.textContent = Math.round(r.before + r.add * k); if (k < 1 && WRAP.el) requestAnimationFrame(tick); })();
      });
    }, 1700);
    setTimeout(function(){
      by1.forEach(function(r, k){ r.line.style.transform = "translateY(" + k * H + "px)"; r.rk.textContent = k + 1; if (k === 0) r.line.classList.add("first"); });
      win.textContent = by1[0].p.name + " wins the GOAT Trophy"; win.classList.add("in");
    }, 3300);
    }
    setTimeout(function(){ if (WRAP.el && WRAP.slides[WRAP.i] === s) wrapChampion(by1[0], runTable); }, 0);
    dur = 0;
  }
  st.textContent = ""; st.appendChild(slide);
  var on = WRAP.el.querySelector(".wr-bars i.on b"); if (on) { on.style.transition = "none"; on.style.width = "0"; void on.offsetWidth; if (dur) { on.style.transition = "width " + dur + "ms linear"; on.style.width = "100%"; } else on.style.width = "100%"; }
  if (dur) WRAP.timer = setTimeout(function(){ wrapGo(1); }, dur);
}

window.__final = { panel:function(){ chalShow(true); }, wrap:function(){ wrapShow(); } };
/* ---------- the photo wall: the far end of the left wall, a collage of team photos; a click opens each one as a badge ----------
   To add a photo: put it in img/, add a line here (y and z = centre on the wall, w = frame width in metres, px = image size). */
var WALL_PHOTOS = [
  /* 27 Nov (Luis): the whole team at the holiday lunch, at the top and bigger than the others */
  { id:"team26", img:"img/team-all.jpg", px:[1280, 650], z:-2.75, y:2.32, w:0.62, name:"The Dimplex Marketing team", role:"Holiday lunch, November 2026" },
  { id:"bb26", img:"img/team-plants.jpg", px:[1100, 467], z:-3.12, y:1.82, w:0.38, name:"Bad Bunny Halloween 2026", role:"The Dimplex team at the office" },
  { id:"arcade", img:"img/team-arcade.jpg", px:[560, 995], z:-2.66, y:1.62, w:0.2, name:"Arcade day", role:"The Dimplex team out of the office" },
  /* 27 Nov (Luis): his photo with Sherif, the hardest mission so far */
  { id:"sherif", img:"img/luis-sherif.jpg", px:[768, 1024], z:-2.33, y:1.86, w:0.17, name:"Luis and Sherif", role:"A photo with Sherif, just the two of them. The hardest mission so far" },
  /* Dec 10 (Luis): the champion, her box mission photo */
  { id:"champ26", img:"img/debbie-champion.jpg", px:[576, 1024], z:-3.22, y:1.36, w:0.22, glow:true, name:"Debbie, Missions Champion 2026", role:"Winner of the GOAT Trophy, Office Missions 2026" }
];
var PHOTO_HITS = [];
WALL_PHOTOS.forEach(function(ph){
  PETS["photo_" + ph.id] = { wide:true, tall:ph.px[1] > ph.px[0], tag:"Team photo", no:"", img:ph.img, name:ph.name, role:ph.role || "", rows:[] };
  var tex = new T.TextureLoader().load(ph.img);
  tex.colorSpace = T.SRGBColorSpace; tex.anisotropy = maxAniso;
  var gr = new T.Group();
  gr.position.set(-2.785, ph.y, ph.z); gr.rotation.y = Math.PI / 2; scene.add(gr);
  var fw = ph.w, fh = fw * ph.px[1] / ph.px[0];
  gr.add(new T.Mesh(new T.BoxGeometry(fw + 0.04, fh + 0.04, 0.02), M("#2b2420", { roughness:0.55 })));
  var mat = new T.Mesh(new T.PlaneGeometry(fw + 0.012, fh + 0.012), M("#f6f4ef", { roughness:0.9 })); mat.position.z = 0.0105; gr.add(mat);
  var pic = new T.Mesh(new T.PlaneGeometry(fw - 0.012, fh - 0.012), new T.MeshStandardMaterial({ map:tex, roughness:0.6, emissive:0xffffff, emissiveMap:tex, emissiveIntensity:0.12 }));
  pic.position.z = 0.012; gr.add(pic);
  var hitM = new T.Mesh(new T.PlaneGeometry(fw + 0.06, fh + 0.06), new T.MeshBasicMaterial({ visible:false })); hitM.position.z = 0.03; gr.add(hitM);
  hitM.userData.photo = "photo_" + ph.id; PHOTO_HITS.push(hitM);
  if (ph.glow) photoGlow(gr, fw + 0.04, fh + 0.04);
});
/* Dec 10 (Luis): the champion photo gets a gold frame and two sparkles running around it, so people click it */
function photoGlow(gr, W, H){
  var gold = new T.MeshBasicMaterial({ color:0xffcf4a, toneMapped:false });
  [[W + 0.02, 0.012, 0, H / 2 + 0.006], [W + 0.02, 0.012, 0, -H / 2 - 0.006], [0.012, H, W / 2 + 0.006, 0], [0.012, H, -W / 2 - 0.006, 0]].forEach(function(b){
    var m = new T.Mesh(new T.PlaneGeometry(b[0], b[1]), gold); m.position.set(b[2], b[3], 0.0115); gr.add(m); });
  var c = document.createElement("canvas"); c.width = c.height = 64; var g = c.getContext("2d"), rg = g.createRadialGradient(32, 32, 0, 32, 32, 32);
  rg.addColorStop(0, "rgba(255,255,255,1)"); rg.addColorStop(0.25, "rgba(255,230,140,0.95)"); rg.addColorStop(1, "rgba(255,200,60,0)"); g.fillStyle = rg; g.fillRect(0, 0, 64, 64);
  var tx = new T.CanvasTexture(c), sps = [0, 0.5].map(function(){ var sp = new T.Sprite(new T.SpriteMaterial({ map:tx, transparent:true, depthWrite:false, blending:T.AdditiveBlending, toneMapped:false })); sp.scale.set(0.09, 0.09, 1); gr.add(sp); return sp; });
  var P = 2 * (W + H);
  function at(u){ var d = ((u % 1) + 1) % 1 * P, x, y;
    if (d < W) { x = -W / 2 + d; y = H / 2; } else if ((d -= W) < H) { x = W / 2; y = H / 2 - d; } else if ((d -= H) < W) { x = W / 2 - d; y = -H / 2; } else { d -= W; x = -W / 2; y = -H / 2 + d; }
    return [x, y]; }
  (function spin(){ var t = performance.now() / 1000; sps.forEach(function(sp, k){ var q = at(t / 4 + k * 0.5); sp.position.set(q[0], q[1], 0.02); var s = 0.075 + 0.025 * Math.sin(t * 6 + k * 3); sp.scale.set(s, s, 1); }); requestAnimationFrame(spin); })();
}
function pick(e){
  var rect = canvas.getBoundingClientRect();
  ndc.set(((e.clientX - rect.left) / rect.width) * 2 - 1, -((e.clientY - rect.top) / rect.height) * 2 + 1);
  ray.setFromCamera(ndc, camera);
  /* the Challenges board on the wall */
  if (CH.board && ray.intersectObject(CH.board.hit, false).length) { chalShow(true); return; }
  /* the GOAT Trophy on the leader's desk */
  if (GOAT.g && GOAT.g.visible && ray.intersectObject(GOAT.hit, false).length) { goatCard(); return; }
  /* the photo wall */
  var phHit = ray.intersectObjects(PHOTO_HITS, false);
  if (phHit.length) { petCard(true, phHit[0].object.userData.photo); return; }
  /* Pixel, Debbie's cat: her own ID card */
  if (CAT.on && CAT.g && CAT.g.visible && CAT.hit && ray.intersectObject(CAT.hit, false).length) { petCard(true, "pixel"); return; }
  /* the dogs sit close together: open the card of the one nearest to the click line */
  var bestDog = null, bestD = 1e9;
  DOGS.list.forEach(function(dg){ if (!dg.root.visible || !dg.hit) return; var hh = ray.intersectObject(dg.hit, false); if (!hh.length) return; var c0 = dg.hit.getWorldPosition(new V3()), dd = ray.ray.distanceSqToPoint(c0); if (dd < bestD) { bestD = dd; bestDog = dg; } });
  if (bestDog) { petCard(true, bestDog.kind === "big" ? "finn" : "nina"); return; }
  var hits = ray.intersectObjects(pickables, false);
  for (var i = 0; i < hits.length; i++) {
    var p = BY[hits[i].object.userData.pid];
    if (p && p.root.visible) { focusOn(p); return; }
  }
}



/* ---------- load the people ---------- */
try {
  GLTF = await new GLTFLoader().loadAsync(MODEL_URL);
} catch (e) { fail("Could not load the 3D people. Check your connection and reload the page."); return; }
GLTF.animations.forEach(function(c){ CLIPS[c.name] = c; });
/* artist rigs orient their bones differently from the Xbot. Re-orient every bone so its rest frame matches the Xbot's
   (same world rotation, same joint position), then re-bind the meshes at that pose: the mesh does not move, and every
   Xbot clip and procedural pose now bends each joint the same way. */
/* glasses on an artist-made head: sized from the head bone length, attached to the head */
/* each person's own hair, built for the mannequin head, then scaled and moved onto the artist-made head */
function realHair(p, model, head, top){
  model.updateMatrixWorld(true);
  var h = model.worldToLocal(head.getWorldPosition(new V3())), tp = model.worldToLocal(top.getWorldPosition(new V3()));
  var k = h.distanceTo(tp) / 0.179, cfg = REAL_MODELS[p.model];
  var g = new T.Group(); model.add(g);
  var oh = p.hair, ohl = p.highlight; if (cfg.hair) p.hair = cfg.hair; if (cfg.highlight) p.highlight = cfg.highlight;
  var hm = new T.MeshStandardMaterial({ color:p.hair, roughness:0.48, envMapIntensity:0.55 });
  var cap = add(G.hcap2, hm, 0.097, 0.114, 0.137, 0, 1.709, -0.008, g);
  cap.rotation.x = -0.42;
  var st = p.style;
  if (st === "curly" || st === "softwave" || st === "straight") {
    /* smooth, flowing locks: tube strands along wavy paths around the back and sides */
    var hl = new T.MeshStandardMaterial({ color:p.highlight || p.hair, roughness:0.45, envMapIntensity:0.55 });
    var part = p.part || 0;
    add(G.hsph, hm, 0.112, 0.108, 0.13, part * 0.3, 1.69, -0.028, g);
    add(G.hsph, hm, 0.106, 0.072, 0.13, part * 0.6, 1.752, -0.004, g);
    if (st === "curly") waveLocks(g, [hm, hl, hm], cfg.locks || 20, { len:0.44 * (cfg.len || 1), amp:0.024 * (cfg.curl || 1), freq:10 * (cfg.freq || 1), thick:0.024 * (cfg.thick || 1), sweep:true, seed:42 });
    else if (st === "softwave") waveLocks(g, [hm, hm, hl], cfg.locks || 16, { len:0.32 * (cfg.len || 1), amp:0.011 * (cfg.curl || 1), freq:5 * (cfg.freq || 1), thick:0.021 * (cfg.thick || 1), sweep:false, seed:17 });
    else waveLocks(g, [hm, hm, hl], 17, { len:0.4, amp:0.0035, freq:2, thick:0.021, sweep:false, seed:23 });
    if (p.framing) [-1, 1].forEach(function(s){
      var fp = [new T.Vector3(s * 0.086, 1.74, 0.07), new T.Vector3(s * 0.098, 1.66, 0.075), new T.Vector3(s * 0.1, 1.56, 0.06), new T.Vector3(s * 0.11, 1.46, 0.045)];
      var fm = new T.Mesh(new T.TubeGeometry(new T.CatmullRomCurve3(fp), 24, 0.012, 8, false), hm); g.add(fm);
    });
  } else if (st === "short") {
    add(G.hsph, hm, 0.1, 0.064, 0.127, 0, 1.758, 0.004, g);
  } else {
    add(G.hsph, hm, 0.104, 0.1, 0.124, 0, 1.68, -0.03, g);
    add(G.hsph, hm, 0.102, 0.066, 0.128, 0, 1.756, 0.0, g);
    if (st === "pony") {
      var pony = add(G.hsph, hm, 0.042, 0.17, 0.046, 0, 1.6, -0.155, g);
      pony.rotation.x = 0.3;
      add(G.cyl, M("#E31837", { roughness:0.5 }), 0.03, 0.024, 0.03, 0, 1.705, -0.136, g, false).rotation.x = 1.1;
    } else {
      var back = add(G.hsph, hm, 0.1, 0.215, 0.06, 0, 1.55, -0.09, g);
      back.rotation.x = 0.12;
      [-1, 1].forEach(function(s){ add(G.hsph, hm, 0.028, 0.13, 0.05, s * 0.088, 1.6, 0.005, g); });
      if (st === "wavy") {
        waveLocks(g, [hm], 10, { len:0.3, amp:0.012, freq:6, thick:0.018, sweep:false, seed:9 });
      } else if (st === "halfup") {
        add(G.hsph, hm, 0.042, 0.04, 0.042, 0, 1.745, -0.128, g);
      }
    }
  }
  /* map the mannequin's skull box onto the new skull box, so the hair hugs the real head */
  var hs = cfg.hairScale || [1, 1, 1], XB = xbotHeadBox(), RB = REAL[p.model].headBox;
  if (RB) {
    var xs = XB.getSize(new V3()), rs = RB.getSize(new V3()), xc = XB.getCenter(new V3()), rc = RB.getCenter(new V3());
    var sx = rs.x / xs.x, sy = rs.y / xs.y, sz = rs.z / xs.z, sxz = (sx + sz) / 2;
    g.scale.set(sxz * hs[0], sy * hs[1], sxz * hs[2]);
    g.position.copy(rc).sub(xc.clone().multiply(g.scale)).add(new V3(0, (cfg.hairY || 0) * rs.y, (cfg.hairZ || 0) * rs.z));
  } else {
    g.scale.set(k * hs[0], k * hs[1], k * hs[2]);
    g.position.set(h.x, h.y, h.z).sub(new V3(0, 1.596, -0.01).multiply(g.scale));
  }
  if (SZ && SZ.costume[p.id]) {
    var before = g.children.length;
    costume(p, g);
    /* the hat sits down over the crown on a real head */
    g.children.slice(before).forEach(function(c){ c.position.y -= cfg.hatDrop || 0.07; c.position.z += 0.01; c.scale.multiplyScalar(cfg.hatScale || 1.24); });
  }
  /* on a real head the mannequin cap reads as a helmet: drop the round shells, keep the strands, and lay a thin scalp
     that hugs the skull instead, open over the forehead */
  if (RB) {
    g.children.slice().forEach(function(c){ if ((c.geometry === G.hcap2 || c.geometry === G.hsph) && c.material === hm) g.remove(c); });
    var rs2 = RB.getSize(new V3()), rc2 = RB.getCenter(new V3());
    var scalp = new T.Mesh(new T.SphereGeometry(1, 40, 22, 0, Math.PI * 2, 0, Math.PI * 0.58), hm);
    scalp.scale.set(rs2.x * 0.535, rs2.y * 0.5, rs2.z * 0.545);
    scalp.position.set(rc2.x, rc2.y + rs2.y * 0.07, rc2.z - rs2.z * 0.035);
    scalp.rotation.x = -0.5;
    scalp.castShadow = true; model.add(scalp);
    model.updateMatrixWorld(true); head.attach(scalp);
  }
  p.hair = oh; p.highlight = ohl;
  mergeByMaterial(g);
  model.updateMatrixWorld(true);
  head.attach(g);
  skinHair(g, model, head, cfg.hairBack);
}
/* hair bends like real hair: the top follows the head, the ends lean a little toward the upper back (20%: at 85% the
   head turned and the hair stayed behind, showing the scalp for a moment, Luis 24 Nov). Rigid on the head, long hair cut through the shoulders while walking and flickered in and out of the back. */
var HAIR_SKIN = !/[?&]hairskin=0/.test(location.search || ""); /* ?hairskin=0 shows the old rigid hair, to compare */
function skinHair(g, model, head, follow){
  var sp = model.getObjectByName("mixamorigSpine2");
  if (!sp || !HAIR_SKIN) return;
  model.updateMatrixWorld(true);
  var toModel = new T.Matrix4().copy(model.matrixWorld).invert();
  var yH = model.worldToLocal(head.getWorldPosition(new V3())).y, yS = model.worldToLocal(sp.getWorldPosition(new V3())).y;
  if (!(yH > yS)) return;
  var skel = new T.Skeleton([head, sp]);
  g.children.slice().forEach(function(m){
    if (!m.isMesh || m.isSkinnedMesh) return;
    var geo = m.geometry.clone().applyMatrix4(new T.Matrix4().multiplyMatrices(toModel, m.matrixWorld));
    var pos = geo.attributes.position, n = pos.count, si = new Uint16Array(n * 4), sw = new Float32Array(n * 4);
    for (var i = 0; i < n; i++) {
      var t = clamp((yH - pos.getY(i)) / (yH - yS), 0, 1), ws = (follow === undefined ? 0.2 : follow) * t * t * (3 - 2 * t);
      si[i * 4] = 0; si[i * 4 + 1] = 1; sw[i * 4] = 1 - ws; sw[i * 4 + 1] = ws;
    }
    geo.setAttribute("skinIndex", new T.Uint16BufferAttribute(si, 4));
    geo.setAttribute("skinWeight", new T.Float32BufferAttribute(sw, 4));
    var sm = new T.SkinnedMesh(geo, m.material);
    sm.frustumCulled = false; sm.castShadow = m.castShadow; sm.receiveShadow = m.receiveShadow; sm.userData = m.userData;
    model.add(sm); sm.updateMatrixWorld(true);
    sm.bind(skel, sm.matrixWorld.clone());
    m.parent.remove(m);
  });
}
/* many small static meshes under one group become one mesh per material: far fewer draw calls */
function mergeByMaterial(g){
  g.updateMatrixWorld(true);
  var inv = g.matrixWorld.clone().invert(), buckets = new Map(), victims = [];
  g.traverse(function(o){
    if (!o.isMesh || o.isSkinnedMesh || Array.isArray(o.material)) return;
    var geo = o.geometry.clone().applyMatrix4(new T.Matrix4().multiplyMatrices(inv, o.matrixWorld));
    if (geo.index) geo = geo.toNonIndexed();
    ["position", "normal", "uv"].forEach(function(k){ if (!geo.attributes[k]) geo.setAttribute(k, new T.Float32BufferAttribute(new Float32Array(geo.attributes.position.count * (k === "uv" ? 2 : 3)), k === "uv" ? 2 : 3)); });
    Object.keys(geo.attributes).forEach(function(k){ if (["position", "normal", "uv"].indexOf(k) < 0) geo.deleteAttribute(k); });
    (buckets.get(o.material) || buckets.set(o.material, []).get(o.material)).push(geo);
    victims.push(o);
  });
  victims.forEach(function(o){ o.parent.remove(o); });
  buckets.forEach(function(geos, mat){
    var mg = BufferGeometryUtils.mergeGeometries(geos, false);
    if (!mg) return;
    var m = new T.Mesh(mg, mat); m.castShadow = false; g.add(m);
  });
}
/* like mergeByMaterial, but the merged meshes keep casting and receiving shadows, and the subtrees in "keep" (parts
   that move on their own) are left as they are. Fewer draw calls on weak laptop GPUs. */
function mergeStatic(g, keep){
  g.updateMatrixWorld(true);
  var inv = g.matrixWorld.clone().invert(), buckets = new Map(), victims = [];
  function kept(o){ for (var q = o; q && q !== g; q = q.parent) if (keep && keep.indexOf(q) >= 0) return true; return false; }
  g.traverse(function(o){
    if (!o.isMesh || o.isSkinnedMesh || Array.isArray(o.material) || kept(o)) return;
    var geo = o.geometry.clone().applyMatrix4(new T.Matrix4().multiplyMatrices(inv, o.matrixWorld));
    if (geo.index) geo = geo.toNonIndexed();
    ["position", "normal", "uv"].forEach(function(k){ if (!geo.attributes[k]) geo.setAttribute(k, new T.Float32BufferAttribute(new Float32Array(geo.attributes.position.count * (k === "uv" ? 2 : 3)), k === "uv" ? 2 : 3)); });
    Object.keys(geo.attributes).forEach(function(k){ if (["position", "normal", "uv"].indexOf(k) < 0) geo.deleteAttribute(k); });
    var key = o.material.uuid + (o.castShadow ? "c" : "") + (o.receiveShadow ? "r" : "");
    var b = buckets.get(key) || buckets.set(key, { mat:o.material, cast:o.castShadow, recv:o.receiveShadow, geos:[] }).get(key);
    b.geos.push(geo); victims.push(o);
  });
  victims.forEach(function(o){ o.parent.remove(o); });
  buckets.forEach(function(b){
    var mg = BufferGeometryUtils.mergeGeometries(b.geos, false);
    if (!mg) return;
    var m = new T.Mesh(mg, b.mat); m.castShadow = b.cast; m.receiveShadow = b.recv; g.add(m);
  });
}
/* skull boxes: the vertices that follow the Head bone, in each model's own space */
function comp(a, i, j){ return j === 0 ? a.getX(i) : j === 1 ? a.getY(i) : j === 2 ? a.getZ(i) : a.getW(i); }
function setComp(a, i, j, v){ if (j === 0) a.setX(i, v); else if (j === 1) a.setY(i, v); else if (j === 2) a.setZ(i, v); else a.setW(i, v); }
function headBoxOf(root){
  root.updateMatrixWorld(true);
  var rootInv = root.matrixWorld.clone().invert(), box = new T.Box3(), v = new V3(), any = false;
  var hasBody = false; root.traverse(function(o){ if (o.isSkinnedMesh && /Body|Surface/.test(o.name)) hasBody = true; });
  root.traverse(function(o){
    if (!o.isSkinnedMesh || (hasBody && !/Body|Surface/.test(o.name)) || /Hair|Eyelash|Eyeleash/.test(o.name) || (o.material && /hair/i.test(o.material.name))) return;
    var hi = o.skeleton.bones.findIndex(function(b){ return b.name === "mixamorigHead"; });
    var pa = o.geometry.attributes.position, si = o.geometry.attributes.skinIndex, sw = o.geometry.attributes.skinWeight;
    for (var i = 0; i < pa.count; i++) {
      for (var j = 0; j < 4; j++) if (comp(si, i, j) === hi && comp(sw, i, j) > 0.6) { v.fromBufferAttribute(pa, i).applyMatrix4(o.bindMatrix).applyMatrix4(rootInv); box.expandByPoint(v); any = true; break; }
    }
  });
  return any ? box : null;
}
var _xbHead = null;
function xbotHeadBox(){ return _xbHead || (_xbHead = headBoxOf(GLTF.scene) || new T.Box3(new V3(-0.09, 1.55, -0.1), new V3(0.09, 1.78, 0.11))); }
/* lipstick: find the mouth on the face mesh (front of the skull, the band between chin and nose) and tint those
   triangles on the face texture with a multiply, so the lips keep their shading */
function paintLips(root, RB, color){
  if (!RB) return;
  root.updateMatrixWorld(true);
  var rootInv = root.matrixWorld.clone().invert(), rs = RB.getSize(new V3()), rc = RB.getCenter(new V3());
  root.traverse(function(o){
    if (!o.isSkinnedMesh || !/Body/.test(o.name) || !o.material.map || !o.material.map.image) return;
    var img = o.material.map.image, W = img.width, H = img.height;
    var c = document.createElement("canvas"); c.width = W; c.height = H; var g = c.getContext("2d"); g.drawImage(img, 0, 0);
    var pa = o.geometry.attributes.position, uv = o.geometry.attributes.uv, v = new V3();
    var ix = o.geometry.index ? o.geometry.index.array : Array.from({ length:pa.count }, function(_, i){ return i; });
    var ok = new Uint8Array(pa.count);
    for (var i = 0; i < pa.count; i++) {
      v.fromBufferAttribute(pa, i).applyMatrix4(o.bindMatrix).applyMatrix4(rootInv);
      var fy = (v.y - RB.min.y) / rs.y;
      if (Math.abs(v.x - rc.x) < rs.x * 0.085 && fy > 0.2 && fy < 0.262 && v.z > RB.max.z - rs.z * 0.09) ok[i] = 1;
    }
    var nOk = 0; for (var i2 = 0; i2 < ok.length; i2++) nOk += ok[i2];

    /* a soft tint, not paint: multiply at partial strength so the lip shape and shading show through */
    g.globalCompositeOperation = "multiply"; g.fillStyle = color; g.globalAlpha = arguments[3] || 0.55; g.filter = "blur(1.5px)";
    var flip = o.material.map.flipY;
    for (var t = 0; t < ix.length; t += 3) {
      var a = ix[t], b = ix[t + 1], d = ix[t + 2];
      if (!(ok[a] && ok[b] && ok[d])) continue;
      g.beginPath();
      [a, b, d].forEach(function(q, n){ var x = uv.getX(q) * W, y = (flip ? 1 - uv.getY(q) : uv.getY(q)) * H; if (n) g.lineTo(x, y); else g.moveTo(x, y); });
      g.closePath(); g.fill();
    }
    var nt = new T.CanvasTexture(c); nt.flipY = o.material.map.flipY; nt.colorSpace = o.material.map.colorSpace; nt.wrapS = o.material.map.wrapS; nt.wrapT = o.material.map.wrapT;
    o.material = o.material.clone(); o.material.map = nt;
  });
}
/* recolour one garment inside a shared texture: pixels whose hue falls in a range (and are saturated enough to be
   fabric, not skin or shadow) take the new colour, keeping their own light and dark */
/* redraw every texture of a model wider than max into a smaller canvas (same orientation, so flipY stays as loaded) */
function shrinkTextures(root, max){
  var done = {};
  root.traverse(function(o){
    if (!o.isMesh || !o.material) return;
    [].concat(o.material).forEach(function(m){
      ["map", "normalMap", "roughnessMap", "metalnessMap", "emissiveMap", "aoMap"].forEach(function(k){
        var t = m[k], img = t && t.image;
        if (!img || done[t.uuid] || !(img.width > max)) return;
        done[t.uuid] = 1;
        var c = document.createElement("canvas"); c.width = max; c.height = Math.max(1, Math.round(img.height * max / img.width));
        c.getContext("2d").drawImage(img, 0, 0, c.width, c.height);
        if (img.close) { try { img.close(); } catch (e) {} }
        t.image = c; t.needsUpdate = true;
      });
    });
  });
}
/* Luis's model is one body with one texture (no separate garment meshes), so his clothes are repainted in the texture:
   the shirt by its blue, the pants and the shoes by where they sit on the texture. A picked colour keeps the fabric
   (each pixel keeps its brightness relative to the garment's average), like the other people's garments. */
function luisRepaint(p){
  var mesh = null; if (!p.root) return;
  p.root.traverse(function(o){ if (!mesh && o.isSkinnedMesh && o.material && o.material.userData.orig) mesh = o; });
  if (!mesh) return;
  var mat = mesh.material, orig = mat.userData.orig, W = mat.userData.wh[0], H = mat.userData.wh[1], cv = mat.map.image;
  var W0 = wardToday()[p.id] || {}, base = REAL_MODELS[p.model].wardBase;
  var cols = { Shirt:W0.Shirt || dayTint(p, "Shirt", base.Shirt), Pants:W0.Pants || null, Shoes:W0.Shoes || null };
  var sx = 1024 / W, sy = 1024 / H, n = W * H, cls = new Uint8Array(n), sum = [0, 0, 0, 0], cnt = [0, 0, 0, 0], i, x, y, k;
  function hsl(r, g, b){ var mx = Math.max(r, g, b), mn = Math.min(r, g, b), l = (mx + mn) / 2, s = mx === mn ? 0 : (l > 0.5 ? (mx - mn) / (2 - mx - mn) : (mx - mn) / (mx + mn)), h = 0; if (mx !== mn) { h = mx === r ? (g - b) / (mx - mn) + (g < b ? 6 : 0) : mx === g ? (b - r) / (mx - mn) + 2 : (r - g) / (mx - mn) + 4; h *= 60; } hsl.h = h; hsl.s = s; hsl.l = l; }
  for (i = 0; i < n; i++) {
    x = (i % W) * sx; y = Math.floor(i / W) * sy;
    var r = orig[i * 4] / 255, g = orig[i * 4 + 1] / 255, b = orig[i * 4 + 2] / 255; hsl(r, g, b);
    k = 0;
    if (hsl.h >= 150 && hsl.h <= 215 && hsl.s >= 0.05 && hsl.l >= 0.05 && hsl.l <= 0.95) k = 1;
    else if (x < 555 && y < 565 && !(hsl.s > 0.3 && hsl.h < 40)) k = 2;
    else if (x > 560 && x < 985 && y > 215 && y < 560 && hsl.l < 0.3 && !(hsl.s > 0.25 && hsl.h < 45)) k = 3;
    cls[i] = k; if (k) { sum[k] += hsl.l; cnt[k]++; }
  }
  var tc = new T.Color(), tgt = [null, cols.Shirt, cols.Pants, cols.Shoes].map(function(c){ if (!c) return null; tc.set(c); var o = {}; tc.getHSL(o); return o; });
  var cx = cv.getContext("2d"), d = cx.createImageData(W, H), px = d.data;
  px.set(orig);
  for (i = 0; i < n; i++) {
    k = cls[i]; if (!k || !tgt[k]) continue;
    var t = tgt[k], r2 = orig[i * 4] / 255, g2 = orig[i * 4 + 1] / 255, b2 = orig[i * 4 + 2] / 255, l0 = (Math.max(r2, g2, b2) + Math.min(r2, g2, b2)) / 2, avg = sum[k] / Math.max(1, cnt[k]);
    var nl = k === 1 ? clamp(t.l + (l0 - 0.5) * 0.9, 0, 1) : clamp(t.l + (l0 - avg) * 0.9, 0, 1);
    tc.setHSL(t.h, t.s, nl); px[i * 4] = tc.r * 255; px[i * 4 + 1] = tc.g * 255; px[i * 4 + 2] = tc.b * 255;
  }
  cx.putImageData(d, 0, 0);
  mat.map.needsUpdate = true;
}
function remapTexture(root, rules){
  root.traverse(function(o){
    if (!o.isSkinnedMesh || !o.material.map || !o.material.map.image || o.userData.remapped) return;
    var mat = o.material, img = mat.map.image, W = img.width, H = img.height;
    var c = document.createElement("canvas"); c.width = W; c.height = H; var g = c.getContext("2d"); g.drawImage(img, 0, 0);
    var d = g.getImageData(0, 0, W, H), px = d.data, orig = new Uint8ClampedArray(px), tc = new T.Color(), hsl = {}, ths = rules.map(function(r){ tc.set(r.to); var o2 = {}; tc.getHSL(o2); return o2; });
    for (var i = 0; i < px.length; i += 4) {
      var r = px[i] / 255, gg = px[i + 1] / 255, b = px[i + 2] / 255, mx = Math.max(r, gg, b), mn = Math.min(r, gg, b), l = (mx + mn) / 2, sat = mx === mn ? 0 : (l > 0.5 ? (mx - mn) / (2 - mx - mn) : (mx - mn) / (mx + mn));
      var h = 0; if (mx !== mn) { h = mx === r ? (gg - b) / (mx - mn) + (gg < b ? 6 : 0) : mx === gg ? (b - r) / (mx - mn) + 2 : (r - gg) / (mx - mn) + 4; h *= 60; }
      for (var k = 0; k < rules.length; k++) {
        var R = rules[k];
        if (h >= R.hue[0] && h <= R.hue[1] && sat >= (R.minSat || 0.12) && l >= (R.minL || 0.05) && l <= (R.maxL || 0.95)) {
          var t = ths[k], nl = clamp(t.l + (l - (R.midL || 0.45)) * 0.9, 0, 1);
          tc.setHSL(t.h, t.s, nl); px[i] = tc.r * 255; px[i + 1] = tc.g * 255; px[i + 2] = tc.b * 255; break;
        }
      }
    }
    g.putImageData(d, 0, 0);
    var nt = new T.CanvasTexture(c); nt.flipY = mat.map.flipY; nt.colorSpace = mat.map.colorSpace; nt.wrapS = mat.map.wrapS; nt.wrapT = mat.map.wrapT;
    o.material = mat.clone(); o.material.map = nt; o.userData.remapped = true; o.material.userData.orig = orig; o.material.userData.wh = [W, H];
  });
}
/* headphones and seasonal hats on an artist-made head that keeps its own hair: built for the mannequin head, then
   mapped onto the real skull box like the hair */
function realExtras(p, model, head){
  var RB = REAL[p.model].headBox; if (!RB || !(p.headphones || (SZ && SZ.costume[p.id]))) return;
  var g = new T.Group(); model.add(g);
  if (p.headphones) {
    var hpDark = M("#1b1e23", { roughness:0.35, metalness:0.3 }), hpRed = M("#E31837", { roughness:0.35 });
    add(G.band3, hpDark, 1.04, 1.06, 1.3, 0, 1.69, 0.004, g);
    [-1, 1].forEach(function(s){
      add(G.cyl, hpDark, 0.05, 0.04, 0.05, s * 0.104, 1.675, 0.004, g).rotation.z = Math.PI / 2;
      add(G.cyl, hpRed, 0.04, 0.012, 0.04, s * 0.128, 1.675, 0.004, g, false).rotation.z = Math.PI / 2;
    });
  }
  if (SZ && SZ.costume[p.id]) { var before = g.children.length; costume(p, g); g.children.slice(before).forEach(function(c){ c.position.y -= 0.03; c.scale.multiplyScalar(1.12); }); }
  var XB = xbotHeadBox(), xs = XB.getSize(new V3()), rs = RB.getSize(new V3()), xc = XB.getCenter(new V3()), rc = RB.getCenter(new V3());
  var sxz = (rs.x / xs.x + rs.z / xs.z) / 2, sy = rs.y / xs.y;
  g.scale.set(sxz, sy, sxz); g.position.copy(rc).sub(xc.clone().multiply(g.scale));
  mergeByMaterial(g);
  model.updateMatrixWorld(true); head.attach(g);
}
/* small hoop earrings at the sides of the real skull */
function realEarrings(p, model, head){
  var RB = REAL[p.model].headBox; if (!RB) return;
  var rs = RB.getSize(new V3()), rc = RB.getCenter(new V3()), m = new T.MeshStandardMaterial({ color:REAL_MODELS[p.model].earrings, roughness:0.25, metalness:0.9 });
  [-1, 1].forEach(function(s){
    var hs2 = REAL_MODELS[p.model].hoop || 1;
    var e = new T.Mesh(new T.TorusGeometry(rs.x * 0.06 * hs2, rs.x * 0.01, 8, 28), m);
    e.position.set(rc.x + s * rs.x * 0.47, rc.y - rs.y * (0.17 + 0.055 * (hs2 - 1)), rc.z - rs.z * 0.06); e.rotation.y = Math.PI / 2;
    e.castShadow = false; model.add(e); model.updateMatrixWorld(true); head.attach(e);
  });
}
function realGlasses(model, head, top){
  model.updateMatrixWorld(true);
  var h = model.worldToLocal(head.getWorldPosition(new V3())), tp = model.worldToLocal(top.getWorldPosition(new V3()));
  var L = h.distanceTo(tp), k = L / 0.179;
  var g = new T.Group(); g.position.set(h.x, h.y + L * 0.37, h.z + 0.108 * k); model.add(g);
  var fr = new T.MeshStandardMaterial({ color:0x111111, roughness:0.35, metalness:0.2 });
  var sun = arguments[3];
  var lens = new T.MeshStandardMaterial({ color:sun ? 0x141618 : 0xbfd4e6, roughness:0.05, transparent:true, opacity:sun ? 0.88 : 0.18 });
  [-1, 1].forEach(function(s){
    /* squarish frames: a rounded rectangle rim, slightly wider than tall */
    var w = 0.044 * k, h = 0.03 * k, r = 0.006 * k, t = 0.0032 * k, cx = s * 0.032 * k;
    var sh = new T.Shape(); sh.moveTo(-w / 2 + r, -h / 2); sh.lineTo(w / 2 - r, -h / 2); sh.quadraticCurveTo(w / 2, -h / 2, w / 2, -h / 2 + r); sh.lineTo(w / 2, h / 2 - r); sh.quadraticCurveTo(w / 2, h / 2, w / 2 - r, h / 2); sh.lineTo(-w / 2 + r, h / 2); sh.quadraticCurveTo(-w / 2, h / 2, -w / 2, h / 2 - r); sh.lineTo(-w / 2, -h / 2 + r); sh.quadraticCurveTo(-w / 2, -h / 2, -w / 2 + r, -h / 2);
    var hole = new T.Path(), wi = w - t * 2, hi = h - t * 2, ri = Math.max(r - t, 0.0005 * k);
    hole.moveTo(-wi / 2 + ri, -hi / 2); hole.lineTo(wi / 2 - ri, -hi / 2); hole.quadraticCurveTo(wi / 2, -hi / 2, wi / 2, -hi / 2 + ri); hole.lineTo(wi / 2, hi / 2 - ri); hole.quadraticCurveTo(wi / 2, hi / 2, wi / 2 - ri, hi / 2); hole.lineTo(-wi / 2 + ri, hi / 2); hole.quadraticCurveTo(-wi / 2, hi / 2, -wi / 2, hi / 2 - ri); hole.lineTo(-wi / 2, -hi / 2 + ri); hole.quadraticCurveTo(-wi / 2, -hi / 2, -wi / 2 + ri, -hi / 2);
    sh.holes.push(hole);
    var rim = new T.Mesh(new T.ExtrudeGeometry(sh, { depth:0.003 * k, bevelEnabled:false, curveSegments:4 }), fr); rim.position.x = cx; g.add(rim);
    var ln = new T.Mesh(new T.PlaneGeometry(wi, hi), lens); ln.position.set(cx, 0, 0.001 * k); g.add(ln);
    var arm = new T.Mesh(new T.BoxGeometry(0.003 * k, 0.003 * k, 0.09 * k), fr); arm.position.set(s * 0.052 * k, 0.004 * k, -0.045 * k); g.add(arm);
  });
  var br = new T.Mesh(new T.BoxGeometry(0.026 * k, 0.003 * k, 0.003 * k), fr); br.position.y = 0.004 * k; g.add(br);
  g.scale.setScalar(0.86); g.position.y -= L * 0.02;
  mergeByMaterial(g);
  head.attach(g);
  /* per face nudge, in the head's own units (glassesOff in REAL_MODELS: [x, y, z]) */
  var off = arguments[4];
  if (off) { g.position.x += off[0]; g.position.y += off[1]; g.position.z += off[2]; }
}
function normalizeRig(sc){
  /* the export can give each garment its own copy of the skeleton (mixamorigHead_4...): point every mesh at the main one */
  var main = {};
  sc.traverse(function(b){ if (b.isBone && !/_\d+$/.test(b.name) && !main[b.name]) main[b.name] = b; });
  sc.updateMatrixWorld(true);
  sc.traverse(function(o){
    if (!o.isSkinnedMesh) return;
    var sk = o.skeleton, nb = sk.bones.map(function(b){ return main[b.name.replace(/_\d+$/, "")] || b; });
    o.bind(new T.Skeleton(nb, sk.boneInverses.map(function(m){ return m.clone(); })), o.bindMatrix.clone());
  });
  var xs = {}, q = new T.Quaternion();
  GLTF.scene.updateMatrixWorld(true);
  GLTF.scene.traverse(function(b){ if (b.isBone) xs[b.name] = b.getWorldQuaternion(new T.Quaternion()); });
  sc.updateMatrixWorld(true);
  var bones = [], wp = new Map(), wq = new Map();
  sc.traverse(function(b){ if (b.isBone) { bones.push(b); wp.set(b, b.getWorldPosition(new V3())); wq.set(b, b.getWorldQuaternion(new T.Quaternion())); } });
  bones.forEach(function(b){
    var par = b.parent; par.updateMatrixWorld(true);
    var pq = par.getWorldQuaternion(new T.Quaternion()), target = xs[b.name] || wq.get(b);
    b.quaternion.copy(pq.invert().multiply(target));
    b.position.copy(par.worldToLocal(wp.get(b).clone()));
    b.updateMatrixWorld(true);
  });
  sc.updateMatrixWorld(true);
  sc.traverse(function(o){ if (o.isSkinnedMesh) o.bind(o.skeleton); });
}
/* the real models get the same clips without position tracks (their rest pose is in different units) */
["idle", "walk", "agree"].forEach(function(n){ var c = CLIPS[n].clone(); c.tracks = c.tracks.filter(function(tk){ return !/\.position$/.test(tk.name); }); CLIPS_R[n] = c; });
T.AnimationUtils.makeClipAdditive(CLIPS.agree);
T.AnimationUtils.makeClipAdditive(CLIPS_R.agree);
/* phones: the visitors' models (Nolan, Elena, Tessa, Grant, Hana) load after the office is on screen, about a third of
   the download; until a visitor's model is in, that visitor keeps the simple look, and swaps once they are out */
var LATER_MODELS = LOWMEM ? PEOPLE.filter(function(g){ return g.guest && g.model && REAL_MODELS[g.model]; }).map(function(g){ return g.model; })
  .filter(function(k){ return !Object.keys(REAL_MODELS).some(function(o){ var c = REAL_MODELS[o]; return (c.shoesFrom && c.shoesFrom.model === k) || (c.pantsFrom && c.pantsFrom.model === k); }); }) : [];
function loadReal(k){
  return new GLTFLoader().setMeshoptDecoder(MeshoptDecoder).loadAsync(LOWMEM ? REAL_MODELS[k].url.replace(/^models\//, "models/lite/") : REAL_MODELS[k].url).then(function(g){
    normalizeRig(g.scene);
    /* match the Xbot by skeleton height: head top over the hips line, measured on both rigs */
    function topY(sc){ sc.updateMatrixWorld(true); var o = sc.getObjectByName("mixamorigHeadTop_End") || sc.getObjectByName("mixamorigHead"), v = new V3(); o.getWorldPosition(v); return v.y; }
    var hx = topY(GLTF.scene), hm = topY(g.scene) || 1;
    REAL[k] = { scene:g.scene, scale:CH_SCALE * (hx / hm) * (REAL_MODELS[k].height / 1.70), headBox:headBoxOf(g.scene) };
    /* Luis's shirt is recoloured in the texture: it follows the look of the day too */
    if (k === "luis" && BY.luis) REAL_MODELS.luis.remap[0].to = dayTint(BY.luis, "Shirt", "#34495e");
    if (REAL_MODELS[k].remap) { try { remapTexture(g.scene, REAL_MODELS[k].remap); } catch (e) { console.warn("remap", e); } }
    if (REAL_MODELS[k].lips) { try { paintLips(g.scene, REAL[k].headBox, REAL_MODELS[k].lips, REAL_MODELS[k].lipsAlpha); } catch (e) { window.__lips = "ERR " + e.message; } }
    if (LOWMEM) shrinkTextures(g.scene, 512);
    g.scene.traverse(function(o){ if (o.isMesh && o.material) { o.material.envMapIntensity = 0.6; } });
  }).catch(function(e){ console.warn("model " + k, e); window.__modelErr = (window.__modelErr || "") + k + ": " + (e && e.message) + "; "; /* if the model fails, that person keeps the current look */ });
}
await Promise.all(Object.keys(REAL_MODELS).filter(function(k){ return LATER_MODELS.indexOf(k) < 0; }).map(loadReal));
PEOPLE.forEach(function(p){ if (p.model && !REAL[p.model]) { if (LATER_MODELS.indexOf(p.model) >= 0) p.modelLater = p.model; p.model = null; } });
/* swap shoes between characters: e.g. flat sneakers instead of heels. Every vertex keeps its offset from the foot bone it
   follows (all rigs share the Xbot bone frames after normalizeRig), scaled by foot length, then binds to the new skeleton */
Object.keys(REAL_MODELS).forEach(function(k){
  var cfg = REAL_MODELS[k], src = cfg.shoesFrom && REAL[cfg.shoesFrom.model], dst = REAL[k];
  if (!src || !dst) return;
  try { swapShoes(dst.scene, src.scene, cfg.shoesFrom); } catch (e) { console.warn("shoes", e); }
});
Object.keys(REAL_MODELS).forEach(function(k){
  var cfg = REAL_MODELS[k], src = cfg.pantsFrom && REAL[cfg.pantsFrom.model], dst = REAL[k];
  if (!src || !dst) return;
  try { swapPants(dst.scene, src.scene, cfg.pantsFrom); } catch (e) { console.warn("pants", e); }
});
/* borrow a whole garment (trousers) from another model: every vertex is carried over through the bones it is
   skinned to, scaled to the new legs, and pushed out a few millimetres so the skin underneath never shows */
function swapPants(dstRoot, srcRoot, opt){
  dstRoot.updateMatrixWorld(true); srcRoot.updateMatrixWorld(true);
  var srcMesh = null, dstBody = null;
  srcRoot.traverse(function(o){ if (o.isSkinnedMesh && o.name.indexOf(opt.mesh) >= 0) srcMesh = o; });
  dstRoot.traverse(function(o){ if (o.isSkinnedMesh && /Body/.test(o.name)) dstBody = o; });
  if (!srcMesh || !dstBody) return;
  dstRoot.traverse(function(o){ if (o.isSkinnedMesh && (opt.hide || []).some(function(h){ return o.name.indexOf(h) >= 0; })) o.visible = false; });
  var sB = {}, dB = {};
  srcMesh.skeleton.bones.forEach(function(b){ sB[b.name] = b; });
  dstBody.skeleton.bones.forEach(function(b){ dB[b.name] = b; });
  function legLen(B){ var a = B.mixamorigLeftUpLeg, f = B.mixamorigLeftFoot; return a && f ? a.getWorldPosition(new V3()).distanceTo(f.getWorldPosition(new V3())) : 1; }
  var sc = legLen(dB) / legLen(sB);
  var newBones = [], idxMap = {}, rel = [];
  srcMesh.skeleton.bones.forEach(function(b, i){
    var d = dB[b.name]; if (!d) return;
    idxMap[i] = newBones.length; newBones.push(d);
    /* source bone space -> scaled -> destination bone space */
    rel[i] = new T.Matrix4().copy(d.matrixWorld).multiply(new T.Matrix4().makeScale(sc, sc, sc)).multiply(b.matrixWorld.clone().invert());
  });
  var g = srcMesh.geometry.clone(), pa = g.attributes.position, si = g.attributes.skinIndex, sw = g.attributes.skinWeight;
  var v = new V3(), acc = new V3(), tv = new V3(), dstInv = dstBody.matrixWorld.clone().invert();
  for (var i = 0; i < pa.count; i++) {
    v.fromBufferAttribute(pa, i).applyMatrix4(srcMesh.bindMatrix);
    acc.set(0, 0, 0); var wsum = 0;
    for (var j = 0; j < 4; j++) {
      var wj = comp(sw, i, j), bj = comp(si, i, j);
      if (wj <= 0 || !rel[bj]) continue;
      tv.copy(v).applyMatrix4(rel[bj]); acc.addScaledVector(tv, wj); wsum += wj;
    }
    if (wsum > 0) acc.multiplyScalar(1 / wsum); else acc.copy(v);
    acc.applyMatrix4(dstInv);
    pa.setXYZ(i, acc.x, acc.y, acc.z);
    for (j = 0; j < 4; j++) { var nb = idxMap[comp(si, i, j)]; setComp(si, i, j, nb === undefined ? 0 : nb); if (nb === undefined) setComp(sw, i, j, 0); }
  }
  g.computeVertexNormals();
  var push = legLen(dB) * 0.012 / dstBody.matrixWorld.getMaxScaleOnAxis(), nr = g.attributes.normal;
  for (i = 0; i < pa.count; i++) pa.setXYZ(i, pa.getX(i) + nr.getX(i) * push, pa.getY(i) + nr.getY(i) * push, pa.getZ(i) + nr.getZ(i) * push);
  g.computeBoundingSphere();
  /* the shorts and the bare legs under the new trousers are cut away, so nothing pokes through */
  dstRoot.traverse(function(o){
    if (!o.isSkinnedMesh || !/Body|Cloth|Shorts/.test(o.name) || !o.geometry.index) return;
    var bones = o.skeleton.bones, gi = o.geometry.index, si2 = o.geometry.attributes.skinIndex, sw2 = o.geometry.attributes.skinWeight, keep = [];
    function onLeg(vi){ var bi = 0, bw = -1; for (var q = 0; q < 4; q++) if (comp(sw2, vi, q) > bw) { bw = comp(sw2, vi, q); bi = comp(si2, vi, q); } return /UpLeg|LeftLeg|RightLeg/.test(bones[bi].name); }
    for (var f = 0; f < gi.count; f += 3) { var A = gi.getX(f), B = gi.getX(f + 1), C = gi.getX(f + 2); if (!(onLeg(A) && onLeg(B) && onLeg(C))) keep.push(A, B, C); }
    o.geometry = o.geometry.clone(); o.geometry.setIndex(keep);
  });
  var m = new T.SkinnedMesh(g, srcMesh.material.clone());
  m.name = "SwappedPants"; m.castShadow = true; m.frustumCulled = false;
  dstBody.parent.add(m);
  m.bind(new T.Skeleton(newBones), dstBody.matrixWorld.clone());
}
function swapShoes(dstRoot, srcRoot, opt){
  dstRoot.updateMatrixWorld(true); srcRoot.updateMatrixWorld(true);
  var srcMesh = null, dstBody = null;
  srcRoot.traverse(function(o){ if (o.isSkinnedMesh && o.name.indexOf(opt.mesh) >= 0) srcMesh = o; });
  dstRoot.traverse(function(o){ if (o.isSkinnedMesh && /Body/.test(o.name)) dstBody = o; });
  if (!srcMesh || !dstBody) return;
  dstRoot.traverse(function(o){ if (o.isSkinnedMesh && (opt.hide || []).some(function(h){ return o.name.indexOf(h) >= 0; })) o.visible = false; });
  var sB = {}, dB = {};
  srcMesh.skeleton.bones.forEach(function(b){ sB[b.name] = b; });
  dstBody.skeleton.bones.forEach(function(b){ dB[b.name] = b; });
  function footLen(B, side){ var f = B["mixamorig" + side + "Foot"], t = B["mixamorig" + side + "ToeBase"]; return f && t ? f.getWorldPosition(new V3()).distanceTo(t.getWorldPosition(new V3())) : 1; }
  var g = srcMesh.geometry.clone(), pa = g.attributes.position, si = g.attributes.skinIndex, sw = g.attributes.skinWeight;
  var v = new V3(), inv = new T.Matrix4(), dstInv = dstBody.matrixWorld.clone().invert();
  var newBones = [], idxMap = {};
  srcMesh.skeleton.bones.forEach(function(b, i){ var d = dB[b.name]; if (!d) return; idxMap[i] = newBones.length; newBones.push(d); });
  /* the foot length comes from the model's own shoes: in heels the foot reads longer, so a model can trim the result */
  var ratio = { Left:footLen(dB, "Left") / footLen(sB, "Left") * (opt.scale || 1), Right:footLen(dB, "Right") / footLen(sB, "Right") * (opt.scale || 1) };
  for (var i = 0; i < pa.count; i++) {
    var best = 0, bw = -1;
    for (var j = 0; j < 4; j++) if (comp(sw, i, j) > bw) { bw = comp(sw, i, j); best = comp(si, i, j); }
    var side = /Right/.test(srcMesh.skeleton.bones[best].name) ? "Right" : "Left";
    var sb = sB["mixamorig" + side + "Foot"], db = dB["mixamorig" + side + "Foot"];
    v.fromBufferAttribute(pa, i).applyMatrix4(srcMesh.bindMatrix);
    inv.copy(sb.matrixWorld).invert(); v.applyMatrix4(inv).multiplyScalar(ratio[side]);
    v.applyMatrix4(db.matrixWorld).applyMatrix4(dstInv);
    pa.setXYZ(i, v.x, v.y, v.z);
    /* the whole shoe follows the foot bone as one piece */
    var fi = newBones.indexOf(db); setComp(si, i, 0, fi); setComp(si, i, 1, 0); setComp(si, i, 2, 0); setComp(si, i, 3, 0);
    setComp(sw, i, 0, 1); setComp(sw, i, 1, 0); setComp(sw, i, 2, 0); setComp(sw, i, 3, 0);
  }
  g.computeVertexNormals();
  /* the model's own bare foot was shaped for its original shoes (heels): under a flat sneaker the heel or toes poke
     out. Fold the body's foot inside the ankle so only the swapped shoe shows. */
  (function(){
    var bg = dstBody.geometry.clone(), bp = bg.attributes.position, bi = bg.attributes.skinIndex, bw = bg.attributes.skinWeight;
    var bones = dstBody.skeleton.bones;
    for (var i = 0; i < bp.count; i++) {
      var best = 0, w = -1;
      for (var j = 0; j < 4; j++) if (comp(bw, i, j) > w) { w = comp(bw, i, j); best = comp(bi, i, j); }
      var bn = bones[best] && bones[best].name || "";
      if (!/(Foot|Toe)/.test(bn)) continue;
      var sd = /Right/.test(bn) ? "Right" : "Left", fb = dB["mixamorig" + sd + "Foot"];
      if (!fb) continue;
      /* move the vertex to the ankle joint (the model is still in its rest pose here, so world to mesh space is enough) */
      v.copy(fb.getWorldPosition(new V3())).applyMatrix4(dstInv);
      bp.setXYZ(i, v.x, v.y, v.z);
    }
    bg.computeVertexNormals();
    dstBody.geometry = bg;
  })();
  var m = new T.SkinnedMesh(g, srcMesh.material.clone());
  m.name = "SwappedShoes"; m.castShadow = true; m.frustumCulled = false;
  dstBody.parent.add(m);
  m.bind(new T.Skeleton(newBones), dstBody.matrixWorld.clone());
}
/* each body's seat height, measured on 24 Nov: everyone sits at the right height from the first frame (before, they
   sat sunk into the chair until the self calibration ran, which on a slow laptop took many seconds). The calibration
   still runs and fine tunes it. */
var SEAT_FIX0 = { erica:0.233, allyson:0.2, stephanie:0.193, debbie:0.208, olivia:0.177, luis:0.124, carla:0.211, stephanieb:0.157, marissa:0.192 };
PEOPLE.forEach(function(p){ if (p.seatFix === undefined && !p.remote) p.seatFix = SEAT_FIX0[p.id] !== undefined ? SEAT_FIX0[p.id] : 0.19; });
PEOPLE.forEach(function(p){ makeRig(p); });
PEOPLE.forEach(function(g){
  if (!g.guest) return;
  g.seat = EXIT_SPOT.clone(); g.side = 0; g.sitHeading = -Math.PI / 2; g.heading = g.sitHeading;
  g.root.position.copy(EXIT_SPOT); g.root.visible = false; g.rig.sit = 0;
  if (g.chip) g.chip.hidden = true;
});
/* ---------- remote colleagues: each one lives in a small scene rendered to a wall screen ---------- */
function homeTex(seed, wall, accent){
  return canvasTex(512, 320, function(g, w, h){
    var r = seeded(seed), i;
    g.fillStyle = wall; g.fillRect(0, 0, w, h);
    g.fillStyle = "rgba(0,0,0,0.06)"; g.fillRect(0, h * 0.82, w, h * 0.18);
    var sky = g.createLinearGradient(0, 30, 0, 170);
    sky.addColorStop(0, "#9cc7ea"); sky.addColorStop(1, "#e3eff7");
    g.fillStyle = "#f4f2ee"; g.fillRect(28, 26, 150, 150);
    g.fillStyle = sky; g.fillRect(36, 34, 134, 134);
    g.fillStyle = "#f4f2ee"; g.fillRect(100, 34, 6, 134); g.fillRect(36, 98, 134, 6);
    g.fillStyle = "#6f5640"; g.fillRect(330, 40, 150, 10); g.fillRect(330, 110, 150, 10); g.fillRect(330, 180, 150, 10);
    for (var shelf = 0; shelf < 3; shelf++) {
      var x = 336;
      while (x < 470) {
        var bw = 8 + r() * 12, bh = 34 + r() * 22;
        g.fillStyle = ["#c44d3a","#3c6e9c","#d9b45a","#5b8c5a","#8a6aa8","#e0dcd2"][Math.floor(r() * 6)];
        g.fillRect(x, 40 + shelf * 70 - bh, bw, bh);
        x += bw + 2;
      }
    }
    g.fillStyle = accent; g.fillRect(220, 50, 70, 90);
    g.fillStyle = "rgba(255,255,255,0.5)"; g.fillRect(228, 58, 54, 74);
    g.fillStyle = "#e8e2d8"; g.fillRect(205, 215, 46, 70);
    for (i = 0; i < 7; i++) { g.fillStyle = i % 2 ? "#3f7d4a" : "#5a9e63"; g.beginPath(); g.ellipse(228 + Math.cos(i) * 18, 200 - i * 6, 14, 30, i * 0.5, 0, 7); g.fill(); }
  });
}
function captionTex(p){
  return canvasTex(512, 64, function(g, w, h){
    g.fillStyle = "rgba(10,12,15,0.62)"; rrect(g, 8, 8, w - 16, h - 16, 12); g.fill();
    g.fillStyle = "#35d07f"; g.beginPath(); g.arc(34, h / 2, 8, 0, 7); g.fill();
    g.fillStyle = "#ffffff"; g.font = "600 24px " + FONT; g.textBaseline = "middle"; g.textAlign = "left";
    g.fillText("Online", 52, h / 2 + 1);
    g.textAlign = "right"; g.font = "700 26px " + FONT;
    g.fillText(p.fullName || p.name, w - 26, h / 2 + 1);
  });
}
REMOTE.forEach(function(p, i){
  var rs = new T.Scene();
  rs.background = new T.Color(i ? "#e9e1d6" : "#dfe6ea");
  rs.environment = scene.environment;
  rs.add(new T.HemisphereLight(0xffffff, 0xb8a58c, 0.7));
  var dl = new T.DirectionalLight(0xfff1e0, 0.9); dl.position.set(1.5, 3, 3); rs.add(dl);
  var back = new T.Mesh(new T.PlaneGeometry(4.4, 2.75), new T.MeshStandardMaterial({ map:homeTex(31 + i * 17, i ? "#e9e1d6" : "#dfe6ea", i ? "#c96f4a" : "#4a7fc9"), roughness:0.9 }));
  back.position.set(0, 1.3, -1.25); rs.add(back);
  add(G.box, M(i ? "#b9936b" : "#d8d2c8", { roughness:0.55 }), 1.5, 0.045, 0.62, 0, 0.74, 0.6, rs, false);
  makeRig(p, rs);
  p.cat = buildCat(rs);
  var cam = new T.PerspectiveCamera(30, 16 / 9, 0.1, 20);
  cam.position.set(0, 1.3, 1.7); cam.lookAt(0, 1.1, 0);
  var rt = new T.WebGLRenderTarget(384, 216, { samples:2 });
  p.rs = rs; p.rcam = cam; p.rt = rt;

  var g = new T.Group(); g.position.set(p.sx, 1.8, -4.0); g.scale.setScalar(0.72); scene.add(g);
  add(G.box, M("#121418", { roughness:0.35, metalness:0.4 }), 2.0, 1.16, 0.07, 0, 0, 0, g);
  var glowM = new T.MeshBasicMaterial({ color:0x8fc0ff, transparent:true, opacity:0.32, blending:T.AdditiveBlending, depthWrite:false });
  var glow = new T.Mesh(G.plane, glowM); glow.scale.set(2.2, 1.36, 1); glow.position.z = -0.03; g.add(glow);
  p.offTex = canvasTex(384, 216, function(gc, w, h){
    gc.fillStyle = "#1b1f25"; gc.fillRect(0, 0, w, h);
    gc.fillStyle = p.shirt; gc.beginPath(); gc.arc(w / 2, h / 2 - 14, 42, 0, 7); gc.fill();
    gc.fillStyle = "#ffffff"; gc.font = "700 34px " + FONT; gc.textAlign = "center"; gc.textBaseline = "middle";
    gc.fillText((p.fullName || p.name).split(" ").map(function(s){ return s.charAt(0); }).join("").slice(0, 2), w / 2, h / 2 - 12);
    gc.fillStyle = "#aab3bd"; gc.font = "600 20px " + FONT; gc.fillText("Camera off", w / 2, h / 2 + 52);
  });
  p.camOff = false;
  var scr = new T.Mesh(G.plane, new T.MeshBasicMaterial({ map:rt.texture }));
  p.scrMat = scr.material; p.liveTex = rt.texture; elecReg(scr.material, 0, function(){ return p.offline ? 0 : 1; });
  scr.scale.set(1.9, 1.07, 1); scr.position.z = 0.037; scr.userData.pid = p.id; g.add(scr);
  pickables.push(scr);
  var capM = new T.Mesh(G.plane, new T.MeshBasicMaterial({ map:captionTex(p), transparent:true, depthWrite:false, toneMapped:false })); elecReg(capM.material);
  capM.scale.set(1.5, 0.1875, 1); capM.position.set(0, -0.43, 0.04); g.add(capM); p.capM = capM;
  var anchor = new T.Object3D(); anchor.position.set(0, 0.74, 0.05); g.add(anchor);
  p.head = anchor; p.screenG = g; p.glowM = glowM;
  p.spot = new V3(p.sx, 0, -3.15);
  p.seat = new V3(p.sx, 0, -4.1);
});
/* Marissa's wall TV, switched off while she is at the corner desk (only with ?marissa=in) */
(MARISSA_IN ? [-1.95] : []).forEach(function(sx){
  var g = new T.Group(); g.position.set(sx, 1.8, -4.0); g.scale.setScalar(0.72); scene.add(g);
  add(G.box, M("#121418", { roughness:0.35, metalness:0.4 }), 2.0, 1.16, 0.07, 0, 0, 0, g);
  var off = new T.Mesh(G.plane, new T.MeshStandardMaterial({ color:"#0a0c0f", roughness:0.22, metalness:0.3 }));
  off.scale.set(1.9, 1.07, 1); off.position.z = 0.037; g.add(off);
});
/* director: a remote colleague's mood (it shows in what people say to them) */
function simRemote(p, t, dt){
  p.mood.v += (moodTarget(p) - p.mood.v) * dt * 0.01;
  moodDrift(p, t);
  if (R() < dt * 0.2) recomputeMood(p);
}
/* off the call: before they start and after 5, and on days off */
function remoteOffline(p){ return !!DAY.closed || DAY.h >= 17 || DAY.h < arriveH(p); }
/* director: a remote colleague answering a video call (the small things they do on camera are a schedule, below) */
function simRemoteAct(p, t){
  if (p.act && t - p.act.t0 > p.act.dur + 0.5) p.act = null;
  if (p.answering && t > p.answering) p.answering = 0;
  if (p.chatWith && (!p.act || p.act.n !== "answer")) startAct(p, "answer", t, 4);
}
function remoteDue(p, t){
  var n = Infinity;
  if (p.act) n = Math.min(n, p.act.t0 + p.act.dur + 0.501);
  if (p.answering) n = Math.min(n, p.answering + 0.001);
  if (p.chatWith && (!p.act || p.act.n !== "answer")) n = t + 1;
  return n;
}
/* what a remote colleague does on camera between calls (a sip, the phone, a stretch): every 7 to 20 s, from a
   world schedule, so it is the same on every screen without the director stepping it */
var REMOTE_ACTS = ["sip", "phone", "stretch", "leanBack", "sip"];
function remoteIdleAct(p, t){
  if (p.chatWith || p.answering || remoteOffline(p)) return null;
  var key = "ract" + p.id, k = gridAt(key, t, 14, 0.5), s0 = gridStart(key, k, 14, 0.5);
  if (!p.idleAct || p.idleAct.k !== k) { var r = wrng(key, k, 1); p.idleAct = { k:k, n:REMOTE_ACTS[Math.floor(r() * REMOTE_ACTS.length)], t0:s0, dur:2.2 + 2 * r(), target:null }; }
  return t - s0 <= p.idleAct.dur + 0.5 ? p.idleAct : null;
}
var CAM_ON = /[?&]cam=on/.test(location.search || "");
function updateRemote(p, t, dt){
  var r = p.rig;
  p.sayText = bubbleAt(p, t);
  r.sit = 1; r.walkTarget = 0;
  /* typing in bursts with short pauses (a world schedule, the same on every screen) */
  p.typeOn = !inGap("rtype" + p.id, t, 6, 0.8, 3.2);
  p.typeAmp = lerp(p.typeAmp, p.typeOn && !p.act ? 1 : 0, 1 - Math.exp(-dt * 4));
  p.glowM.opacity = 0.26 + (p.chatWith || p.answering ? 0.18 : 0) + 0.04 * Math.sin(t * 2 + p.sx);
  /* remote colleagues log off at 5 */
  var offline = remoteOffNow(p);
  if (offline !== !!p.offline) {
    /* the call ends: screen goes black, the name caption and the name tag disappear */
    p.offline = offline; p.capM.visible = !offline; p.scrMat.color.setScalar(offline ? 0 : 1);
    if (!offline) { p.camOff = false; p.scrMat.map = p.liveTex; }
  }
  if (offline) {
    if (!p.camOff || p.scrMat.map !== p.offTex) { p.camOff = true; p.scrMat.map = p.offTex; }
    p.glowM.opacity = 0;
    p.statusNow = onVacation(p) ? "Out of office, on vacation" : DAY.wknd || DAY.fri ? "Offline for the weekend" : DAY.holiday ? "Offline, holiday" : "Offline, back tomorrow";
    return;
  }
  /* now and then the camera goes off for a while, from a world schedule (?cam=on keeps it on, for checking looks) */
  var camOff = !CAM_ON && inGap("rcam" + p.id, t, 205, 30, 120);
  if (camOff !== !!p.camOff || p.scrMat.map !== (camOff ? p.offTex : p.liveTex)) { p.camOff = camOff; p.camOffSaid = false; p.scrMat.map = camOff ? p.offTex : p.liveTex; }
  p.statusNow = p.chatWith ? "On a video call with " + p.chatWith.name : teamCallNow() ? "In the Friday team call" : p.camOff ? "Camera off, still online" : p.status;
  var wAct = p.act;
  if (!wAct || t - wAct.t0 > wAct.dur + 0.5) p.act = remoteIdleAct(p, t);
  updateRig(p, t, dt);
  p.act = wAct;
}

scene.traverse(function(o){ if (o.material && o.material.isMeshStandardMaterial && o.material.envMapIntensity === 1) o.material.envMapIntensity = 0.5; });

/* ---------- post-processing: ground-contact ambient occlusion on larger screens ---------- */
try {
  if (window.__voAO) {
    var cpr = renderer.getPixelRatio();
    composer = new EffectComposer(renderer, new T.WebGLRenderTarget(Math.max(1, stage.clientWidth * cpr), Math.max(1, stage.clientHeight * cpr), { samples:4, type:T.HalfFloatType }));
    composer.addPass(new RenderPass(scene, camera));
    aoPass = new GTAOPass(scene, camera, stage.clientWidth, stage.clientHeight);
    aoPass.gtaoMaterial.defines.PERSPECTIVE_CAMERA = 0;
    aoPass.pdMaterial.defines.PERSPECTIVE_CAMERA = 0;
    aoPass.gtaoMaterial.needsUpdate = true; aoPass.pdMaterial.needsUpdate = true;
    aoPass.updateGtaoMaterial({ radius:0.35, distanceExponent:1.5, thickness:1, scale:1, samples:12 });
    aoPass.updatePdMaterial({ lumaPhi:10, depthPhi:2, normalPhi:3, radius:5, rings:2, samples:12 });
    aoPass.blendIntensity = 0.85;
    composer.addPass(aoPass);
    composer.addPass(new OutputPass());
    composer.setPixelRatio(renderer.getPixelRatio());
    composer.setSize(stage.clientWidth, stage.clientHeight);
  }
} catch (e) { composer = null; aoPass = null; }
loadingEl.hidden = true;
window.__voReady = true;
window.__dropw = DROPW;
window.__dbg = { renderer:renderer, scene:scene, camera:camera, sun:sun, T:T, seasonFx:seasonFx };
window.__vo = { people:BY, focus:function(id){ focusOn(BY[id]); }, ask:function(id, q){ ask(BY[id], q); }, converse:function(id, q){ return converse(BY[id], q).text; }, goal:goal, view:view, season:function(){ SEASONW.next = 1; return SEASON; }, mishap:function(k){ MISHAP.cur = null; return startMishap(k, WT()); }, mishaps:MISHAP, tv:function(id){ return lifeTv(BY[id], WT()); } };
/* ?mishap=cat (or book, spill, chair, restart) makes it happen a few seconds after the page opens, to watch it on demand */
(function(){
  var f = /[?&]mishap=(cat|book|spill|chair|restart)/.exec(location.search || "");
  if (f) setTimeout(function(){ MISHAP.cur = null; startMishap(f[1], WT()); }, 7000);
  /* ?act=luis.write makes someone do an action after a few seconds, for checking */
  var fa = /[?&]act=(\w+)\.(\w+)/.exec(location.search || "");
  if (fa && BY[fa[1]]) setTimeout(function(){ var q = BY[fa[1]]; q.typeOn = false; q.mouseOn = false; startAct(q, fa[2], WT(), 40); }, 7000);
})();
var snapCam = 0;
/* a link like #p-luis opens that person's card on load */
function focusFromHash(){ var m = /^#p-([a-z]+)$/.exec(location.hash || ""); if (m && BY[m[1]]) { focusOn(BY[m[1]]); snapCam = 3; } }
window.addEventListener("hashchange", focusFromHash);
focusFromHash();


/* ---------- running the director ---------- */
/* keys a person has before the world starts (looks, desk, rig, chat panel): everything else is world state or
   drawing state and is cleared when the world starts over; these drawing keys survive a restart */
var BASE_KEYS = null, KEEP_KEYS = { typeAmp:1, mouseAmp:1, swivel:1, heading:1, postW:1, postCur:1, gazeYaw:1, seatFix:1, toeAdj:1, footFix:1, seatCal:1, seatCalT:1, footCal:1,
  skipDt:1, tagW:1, tagH:1, tagAway:1, tagText:1, bubbleOn:1, onScreen:1, rollOff:1, tuck:1, carry:1, carrySteam:1, deskSteam:1, deskSteamP:1, cupAway:1, hotUntil:1, fxSay:1, cupFall:1, idleAct:1, posture:1, postK:1, postPick:1 };
/* the world at the start of its day (SIM.START), the same on every screen */
function resetWorld(){
  var tz = torontoAt(WORLD_NOW());
  SIM.day = { y:tz.y, mo:tz.mo, d:tz.d };
  SIM.on = true; SIM.now = SIM.START; SIM.T = SIM.START - SIM.DT; SIM.minute = -1; SIM.ticks = 0; SIM.due = -Infinity; SIM.d = SIM_D0;
  try {
    dayTick();
    SIM.rng = wrng("director");
    if (!BASE_KEYS) { BASE_KEYS = {}; ALL.forEach(function(p){ var k = {}; Object.keys(p).forEach(function(n){ k[n] = 1; }); BASE_KEYS[p.id] = k; }); }
    ALL.forEach(function(p){ var bk = BASE_KEYS[p.id]; Object.keys(p).forEach(function(n){ if (!bk[n] && !KEEP_KEYS[n]) p[n] = undefined; }); });
    chats = []; CHATQ.end = 0; SAYS.length = 0; CHAT_RECENT.length = 0; WATCHN.n = 0; WATCHN.used = {}; WATCHN.last = 0; WATCHN.am = 0; WATCHN.pm = 0; OFFICE_EV.length = 0; POI = [];
    KNOW = {}; KNOWFROM = {}; RIT_DONE = {}; WNEWS_USED = {}; perceive.wx = undefined; chatter.retry = false;
    HUDDLE.next = 0; HUDDLE.on = null; GUESTS.next = 0; GUESTS.cur = null;
    MISHAP.next = 0; MISHAP.cur = null; MISHAP.book.down = false; MISHAP.book.backAt = 0;
    TREATS.on = false; TREATS.day = 0; TREATS.until = 0; TREATS.at = 99;
    PLYTIX.on = false; PLYTIX.next = 0; PLYTIX.until = 0; PLYTIX.lastAt = 0;
    BOXEV.day = 0; BOXEV.on = false; BOXEV.done = false; BOXEV.open = 0;
    CARRY.day = -1; CARRY.slots = []; CARRY.k = 0; CARRY.cur = null;
    GAME.day = -1; GAME.slots = []; GAME.k = 0; GAME.cur = null;
    DRILL.cur = null; DRILL.doneDay = -1;
    SELFIE.day = -1; SELFIE.slots = []; SELFIE.k = 0; SELFIE.cur = null;
    RACE.day = -1; RACE.done = false; RACE.cur = null;
    PLANE.day = -1; PLANE.slots = []; PLANE.k = 0; PLANE.cur = null;
    FLY.day = -1; FLY.slots = []; FLY.k = 0; FLY.cur = null;
    HOOP.day = -1; HOOP.slots = []; HOOP.k = 0; HOOP.cur = null;
    TOSS.day = -1; TOSS.slots = []; TOSS.k = 0; TOSS.cur = null;
    ITFIX.day = -1; ITFIX.done = false; ITFIX.cur = null; PEOPLE.forEach(function(q){ q.race = null; });
    TEAMCALL.on = false; TEAMCALL.next = 0; TEAMCALL.speaker = null; TEAMCALL.said = {};
    ALONE.next = 0; ALONE.said = [];
    DOGS.petAt = 0; DOGS.pet = 0; DOGW.walk = null; DOGW.list.forEach(function(d){ d.st = 0; d.stretchAt = 0; });
    CAT.on = false; CAT.segs = null; CAT.evs = []; CAT.lastSlot = -1; CAT.next = 0; CAT.prank = ""; CATW.cup = CATW.trophy = CATW.tree = null; DROPW.cur = null; DROPW.day = 0; DROPW.n = 0;
    SEASONW.next = 0; SEASONW.until = 0; SEASONW.cf = 0;
    LIFE.printers.forEach(function(pr){ pr.job = null; });
    ALL.forEach(function(p, i){ simResetPerson(p, i, SIM.START); });
    NAPS.fill(0); STEPS.fill(-1);
  } finally { SIM.on = false; }
}
/* one step of the world at tick time T */
function simTick(T){
  SIM.now = T;
  var mi = Math.floor(T / 60);
  if (mi !== SIM.minute) { SIM.minute = mi; dayTick(); }
  DAY.h = T / 3600;
  for (var i = 0; i < PEOPLE.length; i++) if (T >= NAPS[i]) simAgent(PEOPLE[i], T, SIM.DT);
  /* remote moods move slowly: once a minute of world time is plenty */
  if (T % 60 === 0) REMOTE.forEach(function(p){ simRemote(p, T, 60); });
  for (var j = 0; j < REMOTE.length; j++) simRemoteAct(REMOTE[j], T);
  /* the other parts only when something can happen in them (simDue) */
  var D = SIM.d;
  if (T >= D.chat) simChats(T);
  simPerceive(T, SIM.DT, T >= D.perc);
  if (T >= D.mish) simMishaps(T);
  if (T >= D.guest) guestTick(T);
  if (T >= D.hud) huddleTick(T, SIM.DT);
  simLife(T, SIM.DT, T >= D.life);
  if (T >= D.cat) simCat(T);
  if (T >= D.season) simSeason(T);
  SIM.ticks++;
}
/* nothing left to happen today: everybody gone home in the evening, or the office closed */
function simQuiet(T){
  if (!(DAY.closed || T >= 18.5 * 3600)) return false;
  return PEOPLE.every(function(p){ return p.guest ? p.state === "gone" : p.state === "away" && p.trip && p.trip.kind === "home"; }) && !chats.length;
}
/* the next world second at which anything in the world can happen, worked out from the world state after a step.
   simTo skips the seconds in between (nothing in them would change anything), and each part of the director runs
   only at the steps where something can happen in it (SIM.d). It all reads world state and the clock only, so a
   screen that steps every frame and a screen that builds the day in one go run exactly the same steps. When a
   check waits on something that is hard to time, it asks for the very next second (always safe); when it waits on
   people (who is at their desk), it runs at every step anyway, since only a step can change that. */
var SIM_D0 = { chat:0, perc:0, mish:0, guest:0, hud:0, life:0, cat:0, season:0 };
function simDue(T){
  var h = T / 3600, i, x, hr = Math.floor(T / 3600), D = SIM.d === SIM_D0 ? (SIM.d = {}) : SIM.d;
  var tc = teamCallNow(), tcEnd = 11.5 * 3600, next = T + 1, n = Infinity;
  for (i = 0; i < PEOPLE.length; i++) if (NAPS[i] < n) n = NAPS[i];
  /* remote moods once a minute, and answering calls */
  n = Math.min(n, (Math.floor(T / 60) + 1) * 60);
  for (i = 0; i < REMOTE.length; i++) n = Math.min(n, remoteDue(REMOTE[i], T));
  /* chats: each new line (a laugh can come with it) and the end */
  x = Infinity;
  for (i = 0; i < chats.length; i++) {
    var c = chats[i];
    x = Math.min(x, c.t0 + c.dur + 0.001);
    if (c.bubbles) { var li = c.li === undefined ? -1 : c.li; if (li + 1 < c.lines.length) x = Math.min(x, c.t0 + 0.6 + (li + 1) * LINE_GAP + 0.001); }
  }
  D.chat = x;
  /* the weather changes on the hour */
  D.perc = (hr + 1) * 3600;
  /* mishaps and the quiet-office lines */
  x = ALONE.next;
  if (MISHAP.cur || !MISHAP.next) x = next;
  else {
    x = Math.min(x, T >= MISHAP.next && tc ? tcEnd : MISHAP.next + 0.001);
    if (MISHAP.book.down) x = Math.min(x, MISHAP.book.backAt + 0.001);
  }
  D.mish = x;
  /* visitors from other teams, the managers' huddle */
  D.guest = GUESTS.cur ? Infinity : GUESTS.next || next;
  D.hud = HUDDLE.on || !HUDDLE.next ? next : T >= HUDDLE.next && tc ? tcEnd : HUDDLE.next;
  /* everyday life: printers, the Friday call, Plytix, treats, the sample box, plants, the fireplace, the dogs */
  var dk = dayKey(), run = Infinity;
  x = Infinity;
  for (i = 0; i < LIFE.printers.length; i++) if (LIFE.printers[i].job) x = Math.min(x, LIFE.printers[i].job.t0 + 120.001);
  if (tc) x = Math.min(x, TEAMCALL.on ? TEAMCALL.next + 0.001 : next);
  else { if (TEAMCALL.on) x = next; if (DAY.fri && h < 11) x = Math.min(x, 11 * 3600); }
  if (!PLYTIX.next || PLYTIX.on) x = next;
  else if (T <= PLYTIX.next) x = Math.min(x, PLYTIX.next + 0.001);
  else if (h <= 8.5) x = Math.min(x, 8.5 * 3600 + 1);
  else if (tc) x = Math.min(x, tcEnd);
  else if (h < 16.5 && !DAY.closed) run = 0;
  if (TREATS.day !== dk || BOXEV.day !== dk) x = next;
  if (TREATS.on) x = Math.min(x, TREATS.until * 3600 + 0.001, 16.9 * 3600 + 0.001, leaveOf(PEOPLE[0]) * 3600 + 0.001);
  else if (TREATS.at < 99) { var ta = TREATS.at * 3600; if (T < ta) x = Math.min(x, ta); else if (h < TREATS.at + 0.2) { if (tc) x = Math.min(x, tcEnd); else run = 0; } }
  if (!BOXEV.done && !BOXEV.on && BOXEV.at < 99) { var ba = BOXEV.at * 3600; if (T < ba) x = Math.min(x, ba); else if (h < BOXEV.at + 0.5) x = next; }
  if (DAY.fri && RIT_DONE["water" + dk] === undefined && h < 11.5) x = Math.min(x, h > 10 ? next : 10 * 3600 + 1);
  if (!RIT_DONE["fire" + dk] && h < 10.5 && BY.stephanie && BY.stephanie.state === "sit") { var tw = simWx(T).temp; if (Q_COLD || (tw !== null && tw <= 0)) x = next; }
  x = Math.min(x, dogsDue(T), carryDue(T, next), gameDue(T, next), drillDue(T, next), selfieDue(T, next), raceDue(T, next), planeDue(T, next), itfixDue(T, next), flyDue(T, next), hoopDue(T, next), tossDue(T, next), ev5Due(T, next), epDue(T, next));
  D.life = Math.min(x, run);
  D.cat = catDue(T);
  D.season = seasonDue(T);
  return Math.min(n, D.chat, D.perc, D.mish, D.guest, D.hud, x, D.cat, D.season);
}
/* bring the world up to world time t (whole ticks only, so it never depends on the frame rate). Seconds where
   nothing is due (simDue) are skipped: the same ones on every screen, however the screen got there */
function simTo(t){
  var target = Math.floor(t / SIM.DT) * SIM.DT;
  if (target <= SIM.T) return 0;
  var n = 0;
  SIM.on = true;
  try {
    while (SIM.T < target) {
      if (simQuiet(SIM.T)) { SIM.T = target; break; }
      var next = Math.round((SIM.T + SIM.DT) * 1000) / 1000;
      if (SIM.due > next) {
        var nt = Math.ceil(SIM.due / SIM.DT - 1e-9) * SIM.DT;
        if (nt > target) { SIM.T = target; break; }
        next = nt;
      }
      SIM.T = next;
      simTick(SIM.T); n++;
      SIM.due = simDue(SIM.T);
    }
    /* the drawing reads the hour and the day's labels: keep them at the target second even when it was skipped */
    SIM.now = SIM.T; DAY.h = SIM.T / 3600;
    var mi = Math.floor(SIM.T / 60); if (mi !== SIM.minute) { SIM.minute = mi; dayTick(); DAY.h = SIM.T / 3600; }
  } finally { SIM.on = false; }
  return n;
}
/* ---------- checks: the same world on every screen ----------
   __worldSnap() is what this screen shows now; __worldAt(sec) builds the world from the start of the day up to
   that world second (then puts this screen back where it was) and returns the same kind of snapshot. */
function worldSnap(t){
  var out = {};
  PEOPLE.forEach(function(p){
    var ps = posAt(p, t), tr = p.trip;
    out[p.id] = { state:p.state, trip:tr ? tr.kind + (tr.back ? ":back" : "") : "", x:+ps.x.toFixed(2), z:+ps.z.toFixed(2), heading:+headAt(p, t).toFixed(2), vis:visAt(p, t),
      act:p.act && t >= p.act.t0 && t - p.act.t0 <= p.act.dur ? p.act.n : "", chat:p.chatWith ? p.chatWith.id : "", say:sayAt(p, t) || "", posture:postureAt(p, t) || "", status:p.statusNow || "" };
  });
  /* the rest of the world: Pixel, the dogs, what got knocked over, the remote colleagues, the ghost */
  var cv = new V3(), cs = catPosAt(t, cv), f2 = function(v){ return v.x.toFixed(2) + "," + v.z.toFixed(2); };
  out.__cat = cs ? cs.ph + "@" + f2(cv) + " " + CAT.prank : "";
  out.__dogs = [0, 1].map(function(i){ var d = dogAt(i, t); return d.mode + "@" + f2(d.pos) + (DOGW.list[i].st ? " stretch" + DOGW.list[i].st : ""); }).join(" | ") + (DOGS.pet ? " pet" + DOGS.pet : "");
  out.__knock = ["cup", "trophy", "tree"].map(function(k){ var c = CATW[k]; return c ? k + c.t0 + (c.q ? c.q.id : "") : ""; }).join(" ");
  out.__remote = REMOTE.map(function(p){ return (p.act && t - p.act.t0 <= p.act.dur ? p.act.n + p.act.t0 : "") + "/" + (p.chatWith ? p.chatWith.id : "") + "/" + (sayAt(p, t) || "") + "/" + (inGap("rcam" + p.id, t, 205, 30, 120) ? "camoff" : "cam") + "/" + ((remoteIdleAct(p, t) || {}).n || ""); }).join(" | ");
  var gr = ghostRunAt(t); out.__ghost = gr ? "run" + gr.t0 : "";
  return out;
}
window.__worldSnap = function(){ return worldSnap(SIM.T); };
window.__worldAt = function(sec, viaSec, keep, step){
  var t0 = performance.now();
  resetWorld();
  if (viaSec !== undefined) simTo(viaSec);
  /* step: like a screen left open, a frame at a time (step seconds apart) from viaSec */
  if (step && viaSec !== undefined) for (var x = viaSec; x < sec; x += step) simTo(x);
  simTo(sec);
  var snap = worldSnap(Math.floor(sec)), ms = performance.now() - t0;
  if (!keep) { resetWorld(); simTo(WT()); }
  return { ms:+ms.toFixed(1), snap:snap };
};
window.__sim = SIM;
/* for checks: what every live screen shows at world second t (mode and progress), and the remote cameras */
window.__screensAt = function(t){
  return LIVE_SCREENS.map(function(s2, i){ var L = s2.live; if (!L || !L.tick) return s2.map ? "code" : ""; L.tick(t, 0); return (L.mode || "chat") + ":" + (L.seg === undefined ? "" : L.seg) + (L.msgs ? ":" + L.msgs.length + "/" + L.typing : "") + (L.file ? ":" + L.file + ":" + L.z.toFixed(2) : ""); }).join(" ");
};
/* for checks: move the world on to world second t (no reset) */
window.__simTo = function(t){ return simTo(t); };
/* a check over a stretch of the day: jumps in position between world seconds (teleports), walks, chats and lines */
window.__worldSweep = function(from, to){
  resetWorld(); simTo(from);
  var last = {}, jumps = [], close = [], walks = 0, chatsN = 0, lines = {}, seenChat = new Set(), v = new V3();
  for (var s = from; s <= to; s++) {
    simTo(s);
    for (var k = 0; k < 4; k++) {
      var tt = s + k * 0.25;
      PEOPLE.forEach(function(p){
        var vis = visAt(p, tt), ps = posAt(p, tt, v), L = last[p.id];
        if (vis && L && L.vis && tt - L.t <= 0.26) { var d = Math.hypot(ps.x - L.x, ps.z - L.z); if (d > 0.6) jumps.push(p.id + "@" + tt + " " + L.st + ">" + p.state + " d=" + d.toFixed(2)); }
        last[p.id] = { x:ps.x, z:ps.z, vis:vis, t:tt, st:p.state };
      });
      /* Pixel and the dogs too */
      var cs = catPosAt(tt, v), cvis = !!cs && Math.abs(v.x) < 4.4, CL = last.__cat;
      if (cvis && CL && CL.vis && tt - CL.t <= 0.26) { var dc = Math.hypot(v.x - CL.x, v.z - CL.z); if (dc > 0.6) jumps.push("cat@" + tt + " " + CL.st + ">" + cs.ph + " d=" + dc.toFixed(2)); }
      last.__cat = { x:v.x, z:v.z, vis:cvis, t:tt, st:cs ? cs.ph : "" };
      for (var di = 0; di < 2; di++) {
        var dg = dogAt(di, tt), dvis = dg.mode !== "gone", DL = last["__dog" + di];
        if (dvis && DL && DL.vis && tt - DL.t <= 0.26) { var dd = Math.hypot(dg.pos.x - DL.x, dg.pos.z - DL.z); if (dd > 0.6) jumps.push("dog" + di + "@" + tt + " " + DL.st + ">" + dg.mode + " d=" + dd.toFixed(2)); }
        last["__dog" + di] = { x:dg.pos.x, z:dg.pos.z, vis:dvis, t:tt, st:dg.mode };
      }
    }
    var wk = PEOPLE.filter(function(p){ return p.state === "walk" && visAt(p, s) && p.trip.w && s > p.trip.ts && s < p.trip.ts + p.trip.w.D; });
    for (var i = 0; i < wk.length; i++) for (var j = i + 1; j < wk.length; j++) { var a = posAt(wk[i], s), b = posAt(wk[j], s); if (Math.hypot(a.x - b.x, a.z - b.z) < 0.45) close.push(wk[i].id + "/" + wk[j].id + "@" + s); }
    PEOPLE.forEach(function(p){ if (p.state === "walk" && visAt(p, s)) walks++; var say = sayAt(p, s); if (say) lines[say] = 1; });
    chats.forEach(function(c){ if (!seenChat.has(c)) { seenChat.add(c); chatsN++; } });
  }
  var out = { jumps:jumps.slice(0, 20), nJumps:jumps.length, bumps:close.slice(0, 10), nBumps:close.length, walkSeconds:walks, chats:chatsN, distinctLines:Object.keys(lines).length };
  resetWorld(); simTo(WT());
  return out;
};
window.__simDbg = function(){ return { chats:chats.length, says:SAYS.length, ev:OFFICE_EV.length, poi:POI.length, recent:CHAT_RECENT.length, memo:PEOPLE.map(function(p){ return (p.memo || []).length; }).join(","), goals:PEOPLE.map(function(p){ return p.plan ? p.plan.goals.length : 0; }).join(",") }; };

/* ---------- loop ---------- */
var clock = new T.Clock(), headPos = new V3(), tv = new V3();
var aoFailed = false, DT_MAX = 0.12;
var frameNo = 0, LBL = null;
var PERF = { t0:0, frames:0, done:false };
/* shadows update every frame: skipping frames left a dark "ghost" shadow where someone had been on slow laptops,
   and measured on an Intel UHD 620 the shadow pass costs almost nothing here */
var SHADOW_EVERY = 1;
/* never below the screen's own resolution (1x): lower than that looks pixelated */
var DYN = { t0:performance.now(), frames:0, cap:Math.min(window.devicePixelRatio || 1, 1.5), min:1 };
function degrade(){
  if (composer) { composer = null; return true; }
  if (renderer.getPixelRatio() > 1) { renderer.setPixelRatio(1); return true; }
  if (sun.shadow.mapSize.x > 1024) { sun.shadow.mapSize.set(1024, 1024); if (sun.shadow.map) { sun.shadow.map.dispose(); sun.shadow.map = null; } return true; }
  return false;
}
var STATS = { calls:0, tris:0, ms:0, n:0, last:0, sec:{ agents:0, rigs:0, render:0, labels:0 } };
function mark(name, t0){ STATS.sec[name] += performance.now() - t0; }
window.__voStats = function(){ var n = Math.max(1, STATS.n), sec = {}; Object.keys(STATS.sec).forEach(function(k){ sec[k] = +(STATS.sec[k] / n).toFixed(2); }); return { drawCalls:STATS.calls, triangles:STATS.tris, frameMs:+(STATS.ms / n).toFixed(1), frames:STATS.n, msPerSection:sec, pixelRatio:renderer.getPixelRatio(), ao:!!composer, shadowMap:sun.shadow.mapSize.x, geometries:renderer.info.memory.geometries, textures:renderer.info.memory.textures }; };
renderer.info.autoReset = false;
/* ?fps=1 shows a small frames-per-second counter, to check smoothness on a real screen */
var FPS_EL = null;
if (/[?&]fps=1/.test(location.search || "")) {
  FPS_EL = document.createElement("div");
  FPS_EL.style.cssText = "position:fixed;right:12px;bottom:44px;z-index:99;background:rgba(0,0,0,.65);color:#fff;font:600 12px/1.4 monospace;padding:4px 8px;border-radius:6px;pointer-events:none";
  document.body.appendChild(FPS_EL);
  (function(){ var n0 = 0, t0 = performance.now(); setInterval(function(){ var t1 = performance.now(), n1 = STATS.n; FPS_EL.textContent = Math.round((n1 - n0) * 1000 / (t1 - t0)) + " fps · " + STATS.calls + " draws"; n0 = n1; t0 = t1; }, 1000); })();
}
function frame(){
  requestAnimationFrame(frame);
  if (document.hidden) return;
  var nowMs = performance.now();
  if (STATS.last) { STATS.ms += nowMs - STATS.last; STATS.n++; }
  STATS.last = nowMs;
  STATS.calls = renderer.info.render.calls; STATS.tris = renderer.info.render.triangles;
  renderer.info.reset();
  /* t is world time (seconds since Toronto midnight, the same for every viewer); rt is this page's render clock,
     only for the camera and other things the world never sees */
  var dt = Math.min(clock.getDelta(), DT_MAX), rt = clock.elapsedTime, t = WT();
  /* a new day in the world: start it fresh */
  if (worldDateKey() !== WORLD_DATE) { WORLD_DATE = -1; location.reload(); return; }
  frameNo++;
  if (!LBL) LBL = ALL.slice();
  /* adaptive quality: measure for 3 s, then drop AO, shadow resolution and pixel ratio until we hold about 45 fps */
  if (!PERF.done) {
    PERF.frames++;
    if (!PERF.t0) PERF.t0 = nowMs;
    else if (nowMs - PERF.t0 > 3000) {
      var fps = PERF.frames * 1000 / (nowMs - PERF.t0);
      if (fps >= 45 || !degrade()) PERF.done = true;
      PERF.t0 = nowMs; PERF.frames = 0;
    }
  }

  /* dynamic resolution: when frames get slow (zooming in on people fills the screen with them) the render resolution
     steps down a little, and steps back up once it is smooth again */
  DYN.frames++;
  if (nowMs - DYN.t0 > 1500) {
    var dfps = DYN.frames * 1000 / (nowMs - DYN.t0), pr = renderer.getPixelRatio();
    /* still under 30 fps at 1x after the quality steps (integrated laptop GPUs): allow down to 0.8 */
    if (dfps < 30 && PERF.done && pr <= 1 && DYN.min > 0.8) DYN.min = 0.8;
    if (dfps < 38 && pr > DYN.min) renderer.setPixelRatio(Math.max(DYN.min, pr - 0.1));
    else if (dfps > 56 && pr < DYN.cap) renderer.setPixelRatio(Math.min(DYN.cap, pr + 0.1));
    DYN.t0 = nowMs; DYN.frames = 0;
  }
  var m0 = performance.now();
  /* the world first (whole ticks up to this world second), then everyone is drawn from it */
  simTo(t);
  PEOPLE.forEach(function(p){ poseAgent(p, t, dt); });
  bdayTick(t, dt);
  renderPerceive(t, dt);
  mark("agents", m0); m0 = performance.now();
  /* people off screen animate at a third of the rate */
  PEOPLE.forEach(function(p){ cupTick(p, t); });
  PEOPLE.forEach(function(p){
    p.skipDt = (p.skipDt || 0) + dt;
    if (p.root.visible) { updateRig(p, t, p.skipDt); p.skipDt = 0; }
    else {
      /* out of sight they still slow down and stop, or a walk out of the scene (coffee, lunch, home) never arrives */
      p.rig.walkW = lerp(p.rig.walkW, p.rig.walkTarget, 1 - Math.exp(-dt * 6));
      if (frameNo % 3 === 0) { p.rig.mixer.update(p.skipDt); p.skipDt = 0; }
    }
  });
  REMOTE.forEach(function(p){ updateRemote(p, t, dt); });
  renderMishaps(t, dt);
  officeHours(t, dt);
  screensTick(t, dt);
  renderLife(t, dt);
  if (!(Math.abs(t - (window.__dayT || -9)) < 1)) { window.__dayT = t; clockTick(); }
  wallClockTick();

  mark("rigs", m0);
  var busy = false;
  PEOPLE.forEach(function(p){ if (p.trip && p.trip.kind === "meeting") busy = true; });
  roomLampMat.color.setHex(busy ? 0xff2a3d : 0x29c46b);

  flames.forEach(function(f){
    var nn = noise(t * 7 + f.o);
    f.m.scale.y = f.s * (0.82 + 0.28 * nn);
    f.m.scale.x = (f.m.scale.z > 0.5 ? 1 : 0.55) * (0.92 + 0.1 * noise(t * 5 + f.o * 2));
  });
  var glow = 1.05 + 0.25 * Math.sin(t * 1.4);
  heatStrips.forEach(function(m){ m.material.emissiveIntensity = glow; });
  seasonTick(t, dt);

  if (focus) {
    focus.head.getWorldPosition(headPos);
    if (!focus.root.visible) headPos.copy(focus.trip && focus.trip.kind === "coffee" ? COFFEE_SPOT : EXIT_SPOT).setX(focus.trip && focus.trip.kind === "coffee" ? -4.0 : 4.0).setY(1.6);
    goal.tx = headPos.x; goal.ty = headPos.y - 0.35; goal.tz = headPos.z;
  }
  var kk = snapCam > 0 ? 1 : 1 - Math.exp(-dt * (dragging ? 14 : reduceMotion ? 9 : 3.2));
  if (snapCam > 0) snapCam--;
  view.tx = lerp(view.tx, goal.tx, kk); view.ty = lerp(view.ty, goal.ty, kk); view.tz = lerp(view.tz, goal.tz, kk);
  view.r = lerp(view.r, goal.r, kk); view.th = lerp(view.th, goal.th, kk); view.ph = lerp(view.ph, goal.ph, kk);
  var idle = reduceMotion ? 0 : clamp(nowMs / 1000 - lastInteract - 4, 0, 3) / 3;
  if (lastInteract < 0) idle = reduceMotion ? 0 : 1;
  /* nobody has touched the mouse for 2 minutes: the office turns slowly, a full turn every 4 minutes (for a TV in the background) */
  var still = performance.now() / 1000 - lastMove > SPIN_AFTER && !reduceMotion;
  spinV = lerp(spinV, still ? Math.PI * 2 / 240 : 0, 1 - Math.exp(-dt * (still ? 0.25 : 2.5)));
  spinTh = (spinTh + spinV * dt) % (Math.PI * 2);
  window.__spin = { th:spinTh, v:spinV, idle:performance.now() / 1000 - lastMove };
  var th = view.th + spinTh + idle * 0.04 * Math.sin(rt * 0.17);
  var ph = view.ph + idle * 0.012 * Math.sin(rt * 0.23);
  basis(th, ph);
  camera.position.set(view.tx + camDir.x * 70, view.ty + camDir.y * 70, view.tz + camDir.z * 70);
  camera.lookAt(view.tx, view.ty, view.tz);
  camera.left = -view.r * aspect; camera.right = view.r * aspect; camera.top = view.r; camera.bottom = -view.r;
  camera.updateProjectionMatrix();

  if (focus) {
    focusRing.visible = focus.root.visible && !focus.remote;
    var mk = MOODS[focus.mood.kind].e + " " + MOODS[focus.mood.kind].label;
    if (cMood.textContent !== mk) cMood.textContent = mk;
    focusRing.position.set(focus.root.position.x, 0.012, focus.root.position.z);
    ringMat.opacity = 0.6 + 0.3 * Math.sin(t * 4);
    if (cStatus.textContent !== focus.statusNow) cStatus.textContent = focus.statusNow;
  } else focusRing.visible = false;

  m0 = performance.now();
  /* remote screens: low resolution, one screen per frame */
  if (frameNo % SHADOW_EVERY === 0) renderer.shadowMap.needsUpdate = true;
  var rp = frameNo % 3 === 0 ? REMOTE[(frameNo / 3) % REMOTE.length] : null;
  if (rp && !rp.camOff) { renderer.setRenderTarget(rp.rt); renderer.render(rp.rs, rp.rcam); }
  renderer.setRenderTarget(null);
  if (composer && !aoFailed) {
    try { composer.render(dt); } catch (e) { aoFailed = true; renderer.render(scene, camera); }
  } else renderer.render(scene, camera);
  if (focus && !ptile.hidden) {
    var small = window.innerWidth <= 640;
    ptile.style.bottom = small && !card.hidden ? (card.offsetHeight + 22) + "px" : "";
    var pm = MOODS[focus.mood.kind].e + " " + MOODS[focus.mood.kind].label;
    if (pMood.textContent !== pm) pMood.textContent = pm;
    renderPortrait();
  }

  mark("render", m0); m0 = performance.now();
  /* labels: name only, status on hover or focus; drop the ones that would overlap */
  var w = stage.clientWidth, h = stage.clientHeight, placed = [];
  /* the portrait tile is a see-through window onto the canvas: keep labels out of it */
  if (!ptile.hidden) {
    var tr0 = ptile.getBoundingClientRect(), sr0 = stage.getBoundingClientRect();
    placed.push({ l:tr0.left - sr0.left, r:tr0.right - sr0.left, t:tr0.top - sr0.top, b:tr0.bottom - sr0.top, tile:true });
  }
  var order = LBL.sort(function(a, b){ return (a === focus ? -1 : 0) - (b === focus ? -1 : 0) || (a.remote ? -9 : a.root.position.z) - (b.remote ? -9 : b.root.position.z); });
  order.forEach(function(p){
    var tag = p.tag;
    p.head.getWorldPosition(tv);
    /* out of the scene (home, not in yet, lunch, meeting): the label stays at their empty desk and says why */
    var deskCard = !p.root.visible && !p.guest && !p.remote && !!p.seat;
    tag.classList.toggle("away", deskCard);
    if (deskCard) tv.set(p.seat.x, 1.1, p.seat.z);
    else if (!p.root.visible) tv.copy(EXIT_SPOT).setY(1.6);
    tv.y += p.remote ? 0 : 0.3;
    tv.project(camera);
    p.onScreen = !(tv.z > 1 || tv.x < -1.25 || tv.x > 1.25 || tv.y < -1.25 || tv.y > 1.25);
    if (!p.onScreen || (!p.root.visible && !deskCard && p !== focus) || (p.offline && p !== focus)) { tag.classList.add("off"); drawBubble(p, null); return; }
    drawBubble(p, bubbleAt(p, t));
    var x = (tv.x + 1) / 2 * w, y = (1 - tv.y) / 2 * h;
    if (!p.tagW || p.tagAway !== deskCard) { p.tagAway = deskCard; p.tagW = tag.offsetWidth || 70; p.tagH = tag.offsetHeight || 24; }
    var rect = { l:x - p.tagW / 2, r:x + p.tagW / 2, t:y - p.tagH - 6, b:y - 6 };
    var hit = placed.some(function(q){ return rect.l < q.r + 4 && rect.r > q.l - 4 && rect.t < q.b + 2 && rect.b > q.t - 2; });
    var hitTile = placed.length && placed[0].tile && rect.l < placed[0].r && rect.r > placed[0].l && rect.t < placed[0].b && rect.b > placed[0].t;
    if ((hit && p !== focus && !p.bubbleOn) || hitTile) { tag.classList.add("off"); return; }
    placed.push(rect);
    tag.classList.remove("off");
    tag.style.transform = "translate(" + Math.round(x) + "px," + Math.round(y) + "px) translate(-50%,-100%) translateY(-6px)";
    tag.style.zIndex = p === focus ? 2000 : String(Math.round((1 - tv.z) * 900));
    var stNow = p.guest ? "" : p.statusNow;
    if (p.tagText !== stNow) { p.tagText = stNow; p.tagSt.textContent = stNow; }
  });
  mark("labels", m0);
}
/* the weather the people react to is read once (up to 2.5 s), then the world catches up to now */
try { await Promise.race([Promise.all([WX_FIRST, WNEWS_FIRST, FINAL_FIRST]), new Promise(function(res){ setTimeout(res, 2500); })]); } catch (e) {}
(function(){
  var l0 = performance.now();
  resetWorld();
  var n = simTo(WT());
  SIM.loadMs = +(performance.now() - l0).toFixed(1); SIM.loadTicks = n;
  console.info("[world] caught up " + n + " ticks to " + fmtH(WT() / 3600) + " in " + SIM.loadMs + " ms");
})();
requestAnimationFrame(frame);
/* the visitors' models, one after another, once the office is showing (phones only) */
function guestLook(g){
  if (g.state !== "gone") { setTimeout(function(){ guestLook(g); }, 5000); return; }
  var keep = { seat:g.seat.clone(), side:g.side, sitHeading:g.sitHeading };
  if (g.root && g.root.parent) g.root.parent.remove(g.root);
  var pi = g.rig ? pickables.indexOf(g.rig.proxy) : -1; if (pi >= 0) pickables.splice(pi, 1);
  g.model = g.modelLater; g.modelLater = null;
  makeRig(g);
  g.seat = keep.seat; g.side = keep.side; g.sitHeading = keep.sitHeading; g.heading = g.sitHeading;
  g.root.position.copy(EXIT_SPOT); g.root.visible = false; g.rig.sit = 0;
}
if (LATER_MODELS.length) setTimeout(function later(){
  var k = LATER_MODELS.shift(); if (!k) return;
  loadReal(k).then(function(){
    if (REAL[k]) {
      var cfg = REAL_MODELS[k], ss = cfg.shoesFrom && REAL[cfg.shoesFrom.model], ps = cfg.pantsFrom && REAL[cfg.pantsFrom.model];
      if (ss) { try { swapShoes(REAL[k].scene, ss.scene, cfg.shoesFrom); } catch (e) { console.warn("shoes", e); } }
      if (ps) { try { swapPants(REAL[k].scene, ps.scene, cfg.pantsFrom); } catch (e) { console.warn("pants", e); } }
      PEOPLE.forEach(function(g){ if (g.modelLater === k) guestLook(g); });
    }
    setTimeout(later, 400);
  });
}, 2500);
})();
