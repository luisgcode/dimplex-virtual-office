"""Build the iPhone (Quick Look) USDZ of the office from office.glb, same recipe as a plain ARKit model:
one mesh per material, UsdPreviewSurface, textures at the package root, heavy untextured meshes simplified.
Usage: python glb_to_usdz.py office.glb office.usdz"""
import sys, os, json, struct, io, shutil, tempfile, collections
import numpy as np
from PIL import Image
from pxr import Usd, UsdGeom, UsdShade, Sdf, Gf, Vt, UsdUtils

SRC, OUT = sys.argv[1], os.path.abspath(sys.argv[2])
b = open(SRC, "rb").read()
jl = struct.unpack("<I", b[12:16])[0]
G = json.loads(b[20:20 + jl])
binoff = 20 + jl + 8
BIN = b[binoff:]
CT = {5126: np.float32, 5125: np.uint32, 5123: np.uint16, 5121: np.uint8, 5122: np.int16, 5120: np.int8}
NC = {"SCALAR": 1, "VEC2": 2, "VEC3": 3, "VEC4": 4, "MAT4": 16}

def acc(i):
    a = G["accessors"][i]; bv = G["bufferViews"][a["bufferView"]]
    dt = np.dtype(CT[a["componentType"]]); n = NC[a["type"]]
    off = bv.get("byteOffset", 0) + a.get("byteOffset", 0)
    stride = bv.get("byteStride", 0) or dt.itemsize * n
    raw = np.frombuffer(BIN, dtype=np.uint8, count=stride * (a["count"] - 1) + dt.itemsize * n, offset=off)
    arr = np.lib.stride_tricks.as_strided(raw, shape=(a["count"], dt.itemsize * n), strides=(stride, 1)).copy()
    out = arr.view(dt).reshape(a["count"], n).astype(np.float64 if dt == np.float32 else np.int64)
    if a.get("normalized") and dt != np.float32:
        out = out / np.iinfo(dt).max
    return out

def local(nd):
    if "matrix" in nd: return np.array(nd["matrix"]).reshape(4, 4).T
    T = np.eye(4); T[:3, 3] = nd.get("translation", [0, 0, 0])
    x, y, z, w = nd.get("rotation", [0, 0, 0, 1])
    R = np.eye(4); R[:3, :3] = [[1-2*(y*y+z*z), 2*(x*y-z*w), 2*(x*z+y*w)], [2*(x*y+z*w), 1-2*(x*x+z*z), 2*(y*z-x*w)], [2*(x*z-y*w), 2*(y*z+x*w), 1-2*(x*x+y*y)]]
    S = np.diag(list(nd.get("scale", [1, 1, 1])) + [1])
    return T @ R @ S

def simplify(P, F):
    lo = P.min(0); size = (P.max(0) - lo).max() or 1
    cell = size / (48 if len(P) < 20000 else 64)
    key = np.floor((P - lo) / cell).astype(np.int64)
    k = key[:, 0] * 1000003 + key[:, 1] * 1009 + key[:, 2]
    uk, inv = np.unique(k, return_inverse=True)
    NP = np.zeros((len(uk), 3)); np.add.at(NP, inv, P); NP /= np.bincount(inv)[:, None]
    NF = inv[F]; NF = NF[(NF[:, 0] != NF[:, 1]) & (NF[:, 1] != NF[:, 2]) & (NF[:, 0] != NF[:, 2])]
    return NP, NF

groups = collections.defaultdict(lambda: {"P": [], "UV": [], "F": [], "n": 0})
stats = [0, 0]
def walk(ni, M):
    nd = G["nodes"][ni]; W = M @ local(nd)
    if "mesh" in nd:
        for pr in G["meshes"][nd["mesh"]]["primitives"]:
            if pr.get("mode", 4) != 4: continue
            P = acc(pr["attributes"]["POSITION"])
            P = (np.c_[P, np.ones(len(P))] @ W.T)[:, :3]
            F = acc(pr["indices"]).reshape(-1, 3) if "indices" in pr else np.arange(len(P)).reshape(-1, 3)
            mi = pr.get("material", -1)
            md = G["materials"][mi] if mi >= 0 else {}
            textured = "baseColorTexture" in md.get("pbrMetallicRoughness", {})
            UV = acc(pr["attributes"]["TEXCOORD_0"]) if textured and "TEXCOORD_0" in pr["attributes"] else None
            stats[0] += len(P)
            if UV is None and len(P) > 1500:
                P, F = simplify(P, F)
            stats[1] += len(P)
            g = groups[mi]
            g["P"].append(P); g["F"].append(F + g["n"]); g["n"] += len(P)
            g["UV"].append(UV if UV is not None else np.zeros((len(P), 2)))
    for c in nd.get("children", []): walk(c, W)
for r in G["scenes"][G.get("scene", 0)]["nodes"]: walk(r, np.eye(4))

work = tempfile.mkdtemp()
stage = Usd.Stage.CreateNew(os.path.join(work, "model.usda"))
UsdGeom.SetStageUpAxis(stage, UsdGeom.Tokens.y); UsdGeom.SetStageMetersPerUnit(stage, 1.0)
root = UsdGeom.Xform.Define(stage, "/Root"); stage.SetDefaultPrim(root.GetPrim())
texfile = {}
def texture(ti):
    if ti in texfile: return texfile[ti]
    img = G["images"][G["textures"][ti]["source"]]; bv = G["bufferViews"][img["bufferView"]]
    o = bv.get("byteOffset", 0); im = Image.open(io.BytesIO(BIN[o:o + bv["byteLength"]]))
    im.thumbnail((512, 512))
    alpha = im.mode in ("RGBA", "LA", "P") and im.convert("RGBA").getextrema()[3][0] < 250
    fn = "tex%d.%s" % (ti, "png" if alpha else "jpg")
    (im.convert("RGBA") if alpha else im.convert("RGB")).save(os.path.join(work, fn), **({} if alpha else {"quality": 82}))
    texfile[ti] = (fn, alpha); return texfile[ti]

for n, (mi, g) in enumerate(groups.items()):
    P = np.concatenate(g["P"]); F = np.concatenate(g["F"]); UV = np.concatenate(g["UV"])
    md = G["materials"][mi] if mi >= 0 else {}
    pbr = md.get("pbrMetallicRoughness", {})
    m = UsdGeom.Mesh.Define(stage, "/Root/Office/m%d" % n)
    m.CreatePointsAttr(Vt.Vec3fArray.FromNumpy(P.astype(np.float32)))
    m.CreateFaceVertexCountsAttr(Vt.IntArray.FromNumpy(np.full(len(F), 3, dtype=np.int32)))
    m.CreateFaceVertexIndicesAttr(Vt.IntArray.FromNumpy(F.reshape(-1).astype(np.int32)))
    m.CreateSubdivisionSchemeAttr("none")
    if md.get("doubleSided"): m.CreateDoubleSidedAttr(True)
    mat = UsdShade.Material.Define(stage, "/Root/Looks/mat%d" % n)
    sh = UsdShade.Shader.Define(stage, "/Root/Looks/mat%d/PBR" % n); sh.CreateIdAttr("UsdPreviewSurface")
    sh.CreateInput("metallic", Sdf.ValueTypeNames.Float).Set(float(pbr.get("metallicFactor", 0)))
    sh.CreateInput("roughness", Sdf.ValueTypeNames.Float).Set(float(pbr.get("roughnessFactor", 0.8)))
    bc = pbr.get("baseColorFactor", [1, 1, 1, 1])
    if "baseColorTexture" in pbr:
        uv = UV.copy(); uv[:, 1] = 1.0 - uv[:, 1]
        UsdGeom.PrimvarsAPI(m).CreatePrimvar("st", Sdf.ValueTypeNames.TexCoord2fArray, UsdGeom.Tokens.vertex).Set(Vt.Vec2fArray.FromNumpy(uv.astype(np.float32)))
        fn, alpha = texture(pbr["baseColorTexture"]["index"])
        rd = UsdShade.Shader.Define(stage, "/Root/Looks/mat%d/st" % n); rd.CreateIdAttr("UsdPrimvarReader_float2")
        rd.CreateInput("varname", Sdf.ValueTypeNames.Token).Set("st")
        t = UsdShade.Shader.Define(stage, "/Root/Looks/mat%d/tex" % n); t.CreateIdAttr("UsdUVTexture")
        t.CreateInput("file", Sdf.ValueTypeNames.Asset).Set(Sdf.AssetPath("./" + fn))
        t.CreateInput("st", Sdf.ValueTypeNames.Float2).ConnectToSource(rd.ConnectableAPI(), "result")
        t.CreateInput("wrapS", Sdf.ValueTypeNames.Token).Set("repeat"); t.CreateInput("wrapT", Sdf.ValueTypeNames.Token).Set("repeat")
        if bc[:3] != [1, 1, 1]: t.CreateInput("scale", Sdf.ValueTypeNames.Float4).Set(Gf.Vec4f(bc[0], bc[1], bc[2], 1))
        sh.CreateInput("diffuseColor", Sdf.ValueTypeNames.Color3f).ConnectToSource(t.CreateOutput("rgb", Sdf.ValueTypeNames.Float3))
        if alpha and md.get("alphaMode") in ("BLEND", "MASK"):
            sh.CreateInput("opacity", Sdf.ValueTypeNames.Float).ConnectToSource(t.CreateOutput("a", Sdf.ValueTypeNames.Float))
            if md.get("alphaMode") == "MASK": sh.CreateInput("opacityThreshold", Sdf.ValueTypeNames.Float).Set(float(md.get("alphaCutoff", 0.5)))
    else:
        sh.CreateInput("diffuseColor", Sdf.ValueTypeNames.Color3f).Set(Gf.Vec3f(*bc[:3]))
    if md.get("alphaMode") == "BLEND" and bc[3] < 1 and "baseColorTexture" not in pbr:
        sh.CreateInput("opacity", Sdf.ValueTypeNames.Float).Set(float(bc[3]))
    ef = md.get("emissiveFactor")
    if ef and max(ef) > 0.01: sh.CreateInput("emissiveColor", Sdf.ValueTypeNames.Color3f).Set(Gf.Vec3f(*ef))
    mat.CreateSurfaceOutput().ConnectToSource(sh.ConnectableAPI(), "surface")
    UsdShade.MaterialBindingAPI.Apply(m.GetPrim()).Bind(mat)
stage.GetRootLayer().Save()
cwd = os.getcwd(); os.chdir(work)
if os.path.exists(OUT): os.remove(OUT)
ok = UsdUtils.CreateNewARKitUsdzPackage(Sdf.AssetPath("model.usda"), OUT)
os.chdir(cwd); shutil.rmtree(work, ignore_errors=True)
print("ok", ok, "meshes", len(groups), "points", stats[0], "->", stats[1], "MB", round(os.path.getsize(OUT) / 1e6, 1))
