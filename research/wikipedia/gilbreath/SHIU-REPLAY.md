# Replaying the prime-string input

Use Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Set `NOTEBOOK` to this notebook checkout, `OMA` to a checkout containing commit `f911f82c1f98be7dde01b15cdd6e7c4e1b556293`, and `GILBREATH_BUILD` to a fresh temporary directory. Set `PNT_OLEANS` to the object search path of the built PrimeNumberTheoremAnd checkout at `55270df807213fc3584523d09e0311d7dc073ff5`, including its package dependencies. Export all four variables. The build runs in the Formal Conjectures Lake environment at `f606af160664c5a10952e9a957b100a1cd45bbeb`. [Pinned PNT source and credits](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Original OMA proof files](https://github.com/lefttosolve2/open-math-agents/tree/f911f82c1f98be7dde01b15cdd6e7c4e1b556293/proofs)

The first block reads the exact Git blobs. Three proofs get independent namespaces. The remaining two extend existing namespaces and therefore retain their auxiliary declarations' original names. In those files only the final declaration name changes. Each generated module reports the exact exported theorem's axioms.

```python
from pathlib import Path
import os
import re
import subprocess

repo = Path(os.environ["OMA"])
out = Path(os.environ["GILBREATH_BUILD"])
rev = "f911f82c1f98be7dde01b15cdd6e7c4e1b556293"
prefix = "Erdos427.erdos_427.variants.shiu.R2"

def source(directory, suffix):
    path = directory + "/" + prefix + suffix + ".lean"
    return subprocess.check_output(["git", "-C", repo, "show", rev + ":" + path]).decode()

def save(module, text):
    dest = out.joinpath(*module.split(".")).with_suffix(".lean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(text, encoding="utf-8")

for suffix in ("", ".H1.R1", ".H1.R1.H2.R2"):
    stem = "R_" + (prefix + suffix).replace(".", "_")
    name = "OMA." + stem + ".main"
    save("OMAReductions." + stem, source("reductions", suffix) + "\n#print axioms " + name + "\n")

for suffix in (".H2", ".H1.R1.H3", ".H1.R1.H1", ".H1.R1.H2.R2.H1", ".H1.R1.H2.R2.H2"):
    text = source("proofs", suffix)
    module = "GilbreathShiu" + suffix.replace(".", "")
    name = module + ".OMA.solution"
    if suffix.startswith(".H1.R1.H2.R2."):
        assert text.count("theorem OMA.solution :") == 1
        text = text.replace("theorem OMA.solution :", "theorem " + name + " :")
    else:
        pos = list(re.finditer(r"^import [^\n]+\n", text, re.M))[-1].end()
        text = (text[:pos] + "\nnamespace " + module + "\n" + text[pos:]
                + "\nend " + module)
    save(module, text + "\n#print axioms " + name + "\n")
```

Run the second block with `lake env python3` from the pinned Formal Conjectures checkout. The compiler discovers the ordinary notebook dependencies. The supplemental modules reproduce the progression input, the three OMA reductions, the five proof leaves and the two endpoint compositions. Each named declaration is checked against the three standard axioms. The independent kernel replay uses each full module name, including its namespace components.

```python
from pathlib import Path
import json
import os
import re
import runpy
import shutil
import subprocess as sp

fc = Path.cwd().resolve()
notebook = Path(os.environ["NOTEBOOK"]).resolve()
out = Path(os.environ["GILBREATH_BUILD"]).resolve()
research = notebook / "research"
topic = research / "wikipedia/gilbreath"
runner = runpy.run_path(str(notebook / "scripts/replay-research"))
files = set(research.rglob("*.lean"))
modules = {p.stem: p for p in files}
env = os.environ.copy()
env["LEAN_SRC_PATH"] = os.pathsep.join(
    [str(notebook), *sorted({str(p.parent) for p in files}), env["LEAN_SRC_PATH"]])
picked = [modules[n] for n in ("GilbreathColumnKernelGrowth", "ThetaNaturalPrimeMeans")]
order, targets, aliases = runner["dependency_order"](picked, files, fc, env)
if targets:
    sp.run(["lake", "build", *targets], check=True)
env["LEAN_PATH"] = os.pathsep.join([str(out), os.environ["PNT_OLEANS"], env["LEAN_PATH"]])
for f in order:
    runner["compile_proof"](f, out, env)
    if f in aliases:
        runner["compile_alias"](f, out, env)
runner["replay_kernel"](order, env)

def build(module):
    path = out.joinpath(*module.split(".")).with_suffix(".lean")
    result = sp.run(["lean", "-j2", "--json", "-R", str(out), "-o",
                     path.with_suffix(".olean"), path], cwd=out, env=env,
                    capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    reports = []
    for line in result.stdout.splitlines():
        msg = json.loads(line)
        if msg["severity"] == "error" or msg["kind"] == "hasSorry":
            raise RuntimeError(msg["data"])
        m = re.fullmatch(r"'(.+)' depends on axioms:\s*\[(.*?)\]", msg["data"], re.S)
        if m:
            assert set(map(str.strip, m[2].split(","))) <= runner["ALLOWED_AXIOMS"]
            reports.append(m[1])
    expected = re.findall(r"^#print axioms (\S+)$", path.read_text(), re.M)
    if module == "ThetaPNTCorollaries":
        expected = [x if x == "WeakPNT_AP" else
                    "Arxiv.«2501.03234».ThetaPNTCorollaries." + x for x in expected]
    assert expected and reports == expected, (module, reports, expected)
    expr = ".anonymous"
    for part in module.split("."):
        expr = f"(Lean.Name.str {expr} {json.dumps(part)})"
    kernel = runner["KERNEL_REPLAY"].replace("(.str .anonymous target)", expr)
    ce = env.copy()
    ce["RESEARCH_REPLAY_MODULE"] = module
    ce["RESEARCH_REPLAY_PATH"] = ce.pop("LEAN_PATH")
    sp.run(["lean", "-j2", "--stdin"], cwd=out, input=kernel, text=True, env=ce, check=True)
    print(module, reports, flush=True)

pnt_note = (research / "arxiv/theta-sum/NATURAL-PRIME-MEAN.md").read_text()
pnt_source = re.search(r"^```lean\n(.*?)^```[ \t]*$", pnt_note, re.S | re.M)[1]
(out / "ThetaPNTCorollaries.lean").write_text(pnt_source)
for name in ("GilbreathColumnPNT", "GilbreathShiuSource", "GilbreathOriginalColumnLaw"):
    shutil.copyfile(topic / (name + ".lean.in"), out / (name + ".lean"))
build("ThetaPNTCorollaries")
build("GilbreathColumnPNT")
prefix = "OMAReductions.R_Erdos427_erdos_427_variants_shiu_R2"
for suffix in ("", "_H1_R1", "_H1_R1_H2_R2"):
    build(prefix + suffix)
for suffix in ("H2", "H1R1H3", "H1R1H1", "H1R1H2R2H1", "H1R1H2R2H2"):
    build("GilbreathShiu" + suffix)
build("GilbreathShiuSource")
build("GilbreathOriginalColumnLaw")
```
