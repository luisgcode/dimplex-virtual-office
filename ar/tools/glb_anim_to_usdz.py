"""Animated office for iPhone Quick Look: GLB recorded from the live office (static room + 13 skinned people + one
animation clip) to a USDZ with UsdSkel. Static room merged per material and simplified; people keep their skeletons.
Usage: python glb_anim_to_usdz.py office-anim.glb office.usdz [scale]"""
import sys, os, json, struct, io, shutil, tempfile, collections
import numpy as np
from PIL import Image
from pxr import Usd, UsdGeom, UsdShade, UsdSkel, Sdf, Gf, Vt, UsdUtils

SRC, OUT = sys.argv[1], os.path.abspath(sys.argv[2])
SCALE = float(sys.argv[3]) if len(sys.argv) > 3 else 0.125
FPS = 10
b = open(SRC, "rb").read(); jl = struct.unpack("<I", b[12:16])[0]
G = json.loads(b[20:20 + jl]); BIN = b[20 + jl + 8:]
CT = {5126: np.float32, 5125: np.uint32, 5123: np.uint16, 5121: np.uint8, 5122: np.int16, 5120: np.int8}
NC = {"SCALAR": 1, "VEC2": 2, "VEC3": 3, "VEC4": 4, "MAT4": 16}
def acc(i):
    a = G["accessors"][i]; bv = G["bufferViews"][a["bufferView"]]
    dt = np.dtype(CT[a["componentType"]]); n = NC[a["type"]]
    off = bv.get("byteOffset", 0) + a.get("byteOffset", 0); stride = bv.get("byteStride", 0) or dt.itemsize * n
    raw = np.frombuffer(BIN, dtype=np.uint8, count=stride * (a["count"] - 1) + dt.itemsize * n, offset=off)
    arr = np.lib.stride_tricks.as_strided(raw, shape=(a["count"], dt.itemsize * n), strides=(stride, 1)).copy()
    out = arr.view(dt).reshape(a["count"], n).astype(np.float64 if dt == np.float32 else np.int64)
    if a.get("normalized") and dt != np.float32: out = out / np.iinfo(dt).max
    return out

def q2m(q):
    x, y, z, w = q
    return np.array([[1-2*(y*y+z*z), 2*(x*y-z*w), 2*(x*z+y*w)], [2*(x*y+z*w), 1-2*(x*x+z*z), 2*(y*z-x*w)], [2*(x*z-y*w), 2*(y*z+x*w), 1-2*(x*x+y*y)]])
def trs(t, q, s):
    M = np.eye(4); M[:3, :3] = q2m(q) * np.asarray(s)[None, :]; M[:3, 3] = t; return M
def m2q(R):
    t = np.trace(R)
    if t > 0:
        s = np.sqrt(t + 1) * 2; return np.array([(R[2,1]-R[1,2])/s, (R[0,2]-R[2,0])/s, (R[1,0]-R[0,1])/s, 0.25*s])
    i = np.argmax(np.diag(R))
    if i == 0: s = np.sqrt(1+R[0,0]-R[1,1]-R[2,2])*2; return np.array([0.25*s, (R[0,1]+R[1,0])/s, (R[0,2]+R[2,0])/s, (R[2,1]-R[1,2])/s])
    if i == 1: s = np.sqrt(1+R[1,1]-R[0,0]-R[2,2])*2; return np.array([(R[0,1]+R[1,0])/s, 0.25*s, (R[1,2]+R[2,1])/s, (R[0,2]-R[2,0])/s])
    s = np.sqrt(1+R[2,2]-R[0,0]-R[1,1])*2; return np.array([(R[0,2]+R[2,0])/s, (R[1,2]+R[2,1])/s, 0.25*s, (R[1,0]-R[0,1])/s])
def decomp(M):
    S = np.linalg.norm(M[:3, :3], axis=0); R = M[:3, :3] / np.where(S == 0, 1, S)[None, :]
    if np.linalg.det(R) < 0: S[0] = -S[0]; R[:, 0] = -R[:, 0]
    q = m2q(R); return M[:3, 3].copy(), q / np.linalg.norm(q), S
def gf(M): return Gf.Matrix4d(M.T.tolist())

# animation, resampled to FPS
anim = G["animations"][0] if G.get("animations") else {"channels": [], "samplers": []}
dur = 0
for s in anim["samplers"]: dur = max(dur, acc(s["input"])[-1, 0])
TS = np.arange(0, dur + 1e-6, 1.0 / FPS); NT = len(TS)
chan = collections.defaultdict(dict)
for c in anim["channels"]:
    if "node" not in c["target"]: continue
    s = anim["samplers"][c["sampler"]]; ti = acc(s["input"])[:, 0]; v = acc(s["output"])
    idx = np.clip(np.searchsorted(ti, TS, side="right") - 1, 0, len(ti) - 1)
    nxt = np.minimum(idx + 1, len(ti) - 1); span = np.where(ti[nxt] > ti[idx], ti[nxt] - ti[idx], 1)
    f = np.clip((TS - ti[idx]) / span, 0, 1)[:, None]
    a, bb = v[idx], v[nxt]
    if c["target"]["path"] == "rotation":
        bb = np.where((np.sum(a * bb, 1) < 0)[:, None], -bb, bb); r = a * (1 - f) + bb * f; r /= np.linalg.norm(r, axis=1)[:, None]
    else: r = a * (1 - f) + bb * f
    chan[c["target"]["node"]][c["target"]["path"]] = r
def local_at(ni, k):
    nd = G["nodes"][ni]
    if "matrix" in nd: return np.array(nd["matrix"]).reshape(4, 4).T
    ch = chan.get(ni, {})
    t = ch["translation"][k] if "translation" in ch else nd.get("translation", [0, 0, 0])
    q = ch["rotation"][k] if "rotation" in ch else nd.get("rotation", [0, 0, 0, 1])
    s = ch["scale"][k] if "scale" in ch else nd.get("scale", [1, 1, 1])
    return trs(t, q, s)

parent = {}
for i, nd in enumerate(G["nodes"]):
    for c in nd.get("children", []): parent[c] = i
top = G["scenes"][G.get("scene", 0)]["nodes"][0]
kids = G["nodes"][top].get("children", [])
static_node = [k for k in kids if G["nodes"][k].get("name") == "Static"][0]
people = [k for k in kids if k != static_node]

def chain(frm, to, k=0):
    """matrix of the nodes below frm down to and including to"""
    M = np.eye(4); n = to; path = []
    while n != frm: path.append(n); n = parent[n]
    for n in reversed(path): M = M @ local_at(n, k)
    return M

work = tempfile.mkdtemp()
stage = Usd.Stage.CreateNew(os.path.join(work, "model.usda"))
UsdGeom.SetStageUpAxis(stage, UsdGeom.Tokens.y); UsdGeom.SetStageMetersPerUnit(stage, 1.0)
stage.SetStartTimeCode(0); stage.SetEndTimeCode(NT - 1); stage.SetTimeCodesPerSecond(FPS); stage.SetFramesPerSecond(FPS)
root = UsdGeom.Xform.Define(stage, "/Root"); stage.SetDefaultPrim(root.GetPrim())

texfile = {}; matcache = {}
def texture(ti):
    if ti in texfile: return texfile[ti]
    img = G["images"][G["textures"][ti]["source"]]; bv = G["bufferViews"][img["bufferView"]]
    o = bv.get("byteOffset", 0); im = Image.open(io.BytesIO(BIN[o:o + bv["byteLength"]])); im.thumbnail((512, 512))
    alpha = im.convert("RGBA").getextrema()[3][0] < 250
    fn = "tex%d.%s" % (ti, "png" if alpha else "jpg")
    (im.convert("RGBA") if alpha else im.convert("RGB")).save(os.path.join(work, fn), **({} if alpha else {"quality": 82}))
    texfile[ti] = (fn, alpha); return texfile[ti]
def material(mi):
    if mi in matcache: return matcache[mi]
    n = len(matcache); md = G["materials"][mi] if mi >= 0 else {}; pbr = md.get("pbrMetallicRoughness", {})
    mat = UsdShade.Material.Define(stage, "/Root/Looks/mat%d" % n)
    sh = UsdShade.Shader.Define(stage, mat.GetPath().AppendChild("PBR")); sh.CreateIdAttr("UsdPreviewSurface")
    sh.CreateInput("metallic", Sdf.ValueTypeNames.Float).Set(float(pbr.get("metallicFactor", 0)))
    sh.CreateInput("roughness", Sdf.ValueTypeNames.Float).Set(float(pbr.get("roughnessFactor", 0.8)))
    bc = pbr.get("baseColorFactor", [1, 1, 1, 1])
    if "baseColorTexture" in pbr:
        fn, alpha = texture(pbr["baseColorTexture"]["index"])
        rd = UsdShade.Shader.Define(stage, mat.GetPath().AppendChild("st")); rd.CreateIdAttr("UsdPrimvarReader_float2")
        rd.CreateInput("varname", Sdf.ValueTypeNames.Token).Set("st")
        t = UsdShade.Shader.Define(stage, mat.GetPath().AppendChild("tex")); t.CreateIdAttr("UsdUVTexture")
        t.CreateInput("file", Sdf.ValueTypeNames.Asset).Set(Sdf.AssetPath("./" + fn))
        t.CreateInput("st", Sdf.ValueTypeNames.Float2).ConnectToSource(rd.ConnectableAPI(), "result")
        t.CreateInput("wrapS", Sdf.ValueTypeNames.Token).Set("repeat"); t.CreateInput("wrapT", Sdf.ValueTypeNames.Token).Set("repeat")
        if list(bc[:3]) != [1, 1, 1]: t.CreateInput("scale", Sdf.ValueTypeNames.Float4).Set(Gf.Vec4f(bc[0], bc[1], bc[2], 1))
        sh.CreateInput("diffuseColor", Sdf.ValueTypeNames.Color3f).ConnectToSource(t.CreateOutput("rgb", Sdf.ValueTypeNames.Float3))
        if alpha and md.get("alphaMode") in ("BLEND", "MASK"):
            sh.CreateInput("opacity", Sdf.ValueTypeNames.Float).ConnectToSource(t.CreateOutput("a", Sdf.ValueTypeNames.Float))
            if md.get("alphaMode") == "MASK": sh.CreateInput("opacityThreshold", Sdf.ValueTypeNames.Float).Set(float(md.get("alphaCutoff", 0.5)))
    else:
        sh.CreateInput("diffuseColor", Sdf.ValueTypeNames.Color3f).Set(Gf.Vec3f(*bc[:3]))
        if md.get("alphaMode") == "BLEND" and bc[3] < 1: sh.CreateInput("opacity", Sdf.ValueTypeNames.Float).Set(float(bc[3]))
    ef = md.get("emissiveFactor")
    if ef and max(ef) > 0.01: sh.CreateInput("emissiveColor", Sdf.ValueTypeNames.Color3f).Set(Gf.Vec3f(*ef))
    mat.CreateSurfaceOutput().ConnectToSource(sh.ConnectableAPI(), "surface")
    matcache[mi] = (mat, "baseColorTexture" in pbr); return matcache[mi]

def write_mesh(path, P, F, UV, mi):
    m = UsdGeom.Mesh.Define(stage, path)
    m.CreatePointsAttr(Vt.Vec3fArray.FromNumpy(P.astype(np.float32)))
    m.CreateFaceVertexCountsAttr(Vt.IntArray.FromNumpy(np.full(len(F), 3, dtype=np.int32)))
    m.CreateFaceVertexIndicesAttr(Vt.IntArray.FromNumpy(F.reshape(-1).astype(np.int32)))
    m.CreateSubdivisionSchemeAttr("none")
    mat, textured = material(mi)
    if textured and UV is not None:
        uv = UV.copy(); uv[:, 1] = 1.0 - uv[:, 1]
        UsdGeom.PrimvarsAPI(m).CreatePrimvar("st", Sdf.ValueTypeNames.TexCoord2fArray, UsdGeom.Tokens.vertex).Set(Vt.Vec2fArray.FromNumpy(uv.astype(np.float32)))
    UsdShade.MaterialBindingAPI.Apply(m.GetPrim()).Bind(mat)
    return m

def simplify(P, F):
    lo = P.min(0); size = (P.max(0) - lo).max() or 1; cell = size / (48 if len(P) < 20000 else 64)
    key = np.floor((P - lo) / cell).astype(np.int64); k = key[:, 0] * 1000003 + key[:, 1] * 1009 + key[:, 2]
    uk, inv = np.unique(k, return_inverse=True)
    NP = np.zeros((len(uk), 3)); np.add.at(NP, inv, P); NP /= np.bincount(inv)[:, None]
    NF = inv[F]; NF = NF[(NF[:, 0] != NF[:, 1]) & (NF[:, 1] != NF[:, 2]) & (NF[:, 0] != NF[:, 2])]
    return NP, NF

def prim_data(pr):
    P = acc(pr["attributes"]["POSITION"])
    F = acc(pr["indices"]).reshape(-1, 3) if "indices" in pr else np.arange(len(P)).reshape(-1, 3)
    UV = acc(pr["attributes"]["TEXCOORD_0"]) if "TEXCOORD_0" in pr["attributes"] else None
    return P, F, UV

# ---- static room, merged per material
groups = collections.defaultdict(lambda: {"P": [], "UV": [], "F": [], "n": 0})
allP = []
def walk_static(ni, M):
    nd = G["nodes"][ni]; W = M @ local_at(ni, 0)
    if "mesh" in nd:
        for pr in G["meshes"][nd["mesh"]]["primitives"]:
            if pr.get("mode", 4) != 4: continue
            P, F, UV = prim_data(pr); P = (np.c_[P, np.ones(len(P))] @ W.T)[:, :3]
            mi = pr.get("material", -1); textured = mi >= 0 and "baseColorTexture" in G["materials"][mi].get("pbrMetallicRoughness", {})
            if not textured:
                UV = None
                if len(P) > 1500: P, F = simplify(P, F)
            g = groups[mi]; g["P"].append(P); g["F"].append(F + g["n"]); g["n"] += len(P)
            g["UV"].append(UV if UV is not None else np.zeros((len(P), 2))); allP.append(P)
    for c in nd.get("children", []): walk_static(c, W)
walk_static(static_node, np.eye(4))
allP = np.concatenate(allP); lo, hi = allP.min(0), allP.max(0)
center = np.array([(lo[0] + hi[0]) / 2, lo[1], (lo[2] + hi[2]) / 2])
office = UsdGeom.Xform.Define(stage, "/Root/Office")
office.AddScaleOp().Set(Gf.Vec3f(SCALE, SCALE, SCALE)); office.AddTranslateOp().Set(Gf.Vec3d(*(-center)))
for n, (mi, g) in enumerate(groups.items()):
    write_mesh("/Root/Office/Static/m%d" % n, np.concatenate(g["P"]), np.concatenate(g["F"]), np.concatenate(g["UV"]), mi)

# ---- people
joint_set = set(j for s in G.get("skins", []) for j in s["joints"])
def under(n, anc):
    while n in parent:
        n = parent[n]
        if n == anc: return True
    return False
for pk, P0 in enumerate(people):
    base = "/Root/Office/People/p%d" % pk
    sr = UsdSkel.Root.Define(stage, base)
    tOp = sr.AddTranslateOp(); rOp = sr.AddOrientOp(); sOp = sr.AddScaleOp()
    for k in range(NT):
        t, q, s = decomp(local_at(P0, k))
        tOp.Set(Gf.Vec3d(*t), k); rOp.Set(Gf.Quatf(float(q[3]), float(q[0]), float(q[1]), float(q[2])), k); sOp.Set(Gf.Vec3f(*map(float, s)), k)
    desc = []
    def dfs(n):
        for c in G["nodes"][n].get("children", []): desc.append(c); dfs(c)
    dfs(P0)
    skinned = [i for i in desc if "skin" in G["nodes"][i]]
    joints = [i for i in desc if i in joint_set]
    jidx = {j: n for n, j in enumerate(joints)}
    def pjoint(j):
        n = j
        while n in parent and parent[n] != P0:
            n = parent[n]
            if n in jidx: return n
        return None
    names = {}
    for j in joints:
        pj = pjoint(j); names[j] = ("j%d" % j) if pj is None else names[pj] + "/j%d" % j
    # bind = inverse of the inverse bind matrix (first skin that has the joint)
    bind = {}
    for sn in skinned:
        sk = G["skins"][G["nodes"][sn]["skin"]]; ibm = acc(sk["inverseBindMatrices"]).reshape(-1, 4, 4).transpose(0, 2, 1)
        for a, j in enumerate(sk["joints"]):
            if j not in bind: bind[j] = np.linalg.inv(ibm[a])
    skel = UsdSkel.Skeleton.Define(stage, base + "/Skel")
    skel.CreateJointsAttr([names[j] for j in joints])
    skel.CreateBindTransformsAttr(Vt.Matrix4dArray([gf(bind.get(j, chain(P0, j))) for j in joints]))
    def jlocal(j, k):
        pj = pjoint(j); return chain(P0 if pj is None else pj, j, k)
    skel.CreateRestTransformsAttr(Vt.Matrix4dArray([gf(jlocal(j, 0)) for j in joints]))
    an = UsdSkel.Animation.Define(stage, base + "/Skel/Anim"); an.CreateJointsAttr([names[j] for j in joints])
    ta, ra, sa = an.CreateTranslationsAttr(), an.CreateRotationsAttr(), an.CreateScalesAttr()
    for k in range(NT):
        T_, R_, S_ = [], [], []
        for j in joints:
            t, q, s = decomp(jlocal(j, k)); T_.append(Gf.Vec3f(*map(float, t))); R_.append(Gf.Quatf(float(q[3]), float(q[0]), float(q[1]), float(q[2]))); S_.append(Gf.Vec3h(*map(float, s)))
        ta.Set(Vt.Vec3fArray(T_), k); ra.Set(Vt.QuatfArray(R_), k); sa.Set(Vt.Vec3hArray(S_), k)
    UsdSkel.BindingAPI.Apply(skel.GetPrim()).CreateAnimationSourceRel().SetTargets([an.GetPath()])
    mcount = 0
    def bind_mesh(m, JI, JW):
        api = UsdSkel.BindingAPI.Apply(m.GetPrim())
        api.CreateSkeletonRel().SetTargets([skel.GetPath()])
        api.CreateJointIndicesPrimvar(False, 4).Set(Vt.IntArray.FromNumpy(JI.reshape(-1).astype(np.int32)))
        api.CreateJointWeightsPrimvar(False, 4).Set(Vt.FloatArray.FromNumpy(JW.reshape(-1).astype(np.float32)))
        api.CreateGeomBindTransformAttr(Gf.Matrix4d(1))
    for sn in skinned:
        nd = G["nodes"][sn]; sk = G["skins"][nd["skin"]]
        ibm = acc(sk["inverseBindMatrices"]).reshape(-1, 4, 4).transpose(0, 2, 1)
        for pr in G["meshes"][nd["mesh"]]["primitives"]:
            P, F, UV = prim_data(pr)
            JI = acc(pr["attributes"]["JOINTS_0"]).astype(np.int64); JW = acc(pr["attributes"]["WEIGHTS_0"])
            # this skin's bind can differ from the skeleton's: move points so skel bind @ points == this skin's bind
            X = bind[sk["joints"][int(np.argmax(np.bincount(JI[:, 0])))]] @ ibm[int(np.argmax(np.bincount(JI[:, 0])))]
            P = (np.c_[P, np.ones(len(P))] @ X.T)[:, :3]
            JI = np.vectorize(lambda a: jidx[sk["joints"][a]])(JI)
            JW = JW / np.maximum(JW.sum(1, keepdims=True), 1e-8)
            m = write_mesh(base + "/s%d" % mcount, P, F, UV, pr.get("material", -1)); mcount += 1
            bind_mesh(m, JI, JW)
    # meshes that ride on a bone (hats, glasses) or on the person without a bone
    for i in desc:
        nd = G["nodes"][i]
        if "mesh" not in nd or "skin" in nd: continue
        n = i; jt = None
        while n in parent and n != P0:
            n = parent[n]
            if n in jidx: jt = n; break
        for pr in G["meshes"][nd["mesh"]]["primitives"]:
            if pr.get("mode", 4) != 4: continue
            P, F, UV = prim_data(pr)
            if jt is None: continue  # markers that float over the person in the live office
            M = bind.get(jt, chain(P0, jt)) @ chain(jt, i)
            P = (np.c_[P, np.ones(len(P))] @ M.T)[:, :3]
            m = write_mesh(base + "/r%d" % mcount, P, F, UV, pr.get("material", -1)); mcount += 1
            JI = np.zeros((len(P), 4), dtype=np.int64); JI[:, 0] = jidx[jt]; JW = np.zeros((len(P), 4)); JW[:, 0] = 1
            bind_mesh(m, JI, JW)
    print("person", pk, "joints", len(joints), "meshes", mcount, flush=True)

stage.GetRootLayer().Save()
cwd = os.getcwd(); os.chdir(work)
if os.path.exists(OUT): os.remove(OUT)
ok = UsdUtils.CreateNewARKitUsdzPackage(Sdf.AssetPath("model.usda"), OUT)
os.chdir(cwd); shutil.rmtree(work, ignore_errors=True)
print("ok", ok, "frames", NT, "static meshes", len(groups), "MB", round(os.path.getsize(OUT) / 1e6, 1))
