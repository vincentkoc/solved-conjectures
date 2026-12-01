# Deterministic trace complexity at every word length

Let \(D(n)=\mathrm{Green92.numTraces}(n)\). It is the minimum number of independent deletion traces at deletion probability \(1/2\) for which one deterministic decoder is at least \(90\%\) correct on **every** binary word of length \(n\). For each real \(0<c<1/(4\log 2)\), every sufficiently large integer \(n\) satisfies
\[
 D(n)\ \ge\ n^{\,c\log((\log n)/8)}.
\]
Consequently \(D(n)/n^a\to\infty\) for every fixed real \(a\). The analytical estimate is OpenAI’s quantitative sample lower bound. The notebook transfers it to the minimum in Green’s precise model. The order of \(D(n)\) up to constant factors remains open. [Pinned Green 92](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/92.lean) · [OpenAI, *Quantitative lower bounds for trace reconstruction*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/paper.pdf) · [Lean transfer](Green92SuperpolynomialDeterministicTraces.lean.in)

## Comparing the two minima

Let \(T(n)\) be OpenAI’s least randomized budget at deletion probability \(1/2\) and success \(2/3\). For **every** \(n\), including zero,
\[
 T(n)\le D(n)\le 40T(n).
\]
For the first inequality, a deterministic decoder gives a point mass at its answer. A Boolean retention mask corresponds bijectively to its finite set of kept positions. At deletion probability \(1/2\) every mask has the same weight, so the randomized success functional equals Green’s finite counting probability. This gives the lower comparison even at success \(9/10\), as required to transfer the paper’s exponent. The full-length trace argument formalized by ivillar supplies a feasible deterministic budget, so its natural infimum is attained. The underlying OMA reduction credits Marcus Buffett. [Uniform-mask identity](Green92UniformTraceEstimators.lean) · [Comparison at equal confidence](Green92QuantitativeTraceTransfer.lean.in) · [OMA feasibility proof](https://github.com/lefttosolve2/open-math-agents/pull/5494)

For the reverse inequality, partition \(40m\) traces into independent batches of size \(m\). A randomized estimator gives each candidate word a score between zero and one on each batch. Output any word scoring strictly above half the total over all batches, with an arbitrary default when none qualifies. At most one word qualifies. For the true word, write \(p_i\) for its score in batch \(i\). A decoding error implies \(\sum_i p_i\le20\). Since \(2^{-p}\le1-p/2\) on \([0,1]\), that error implies \(\prod_i(1-p_i/2)\ge 2^{-20}\). Each batch has mean score at least \(2/3\). Factoring the expectation gives error at most \(2^{20}(2/3)^{40}=(8/9)^{20}<1/10\). The proof works uniformly over all true words. [Score bound](Green92ConfidenceConversion.lean) · [Forty-batch comparison](Green92DeterministicTraceComparison.lean.in)

OpenAI’s theorem applies to variable lengths and deletion probabilities when \(q^3\log n\to\infty\). Taking consecutive lengths and \(q=1/2\) gives the stated exponent. Chase’s lower bound in the pinned notebook has exponent \(3/2\), a logarithmic loss and the congruence \(n\equiv3\pmod4\). The OMA hard-pair contribution treats that testing reduction. Here the uniform estimate holds at every sufficiently large length and concerns the worst-case number of traces. [OpenAI’s Lean theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/TraceReconstruction.lean) · [Chase testing reduction in OMA](https://github.com/lefttosolve2/open-math-agents/pull/48676) · [Pinned variants](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/92.lean)

## Replay on Lean 4.33.1

Use the pinned Formal Conjectures checkout with its dependencies and Green 92 built. Set `FC`, `NOTEBOOK`, `OAI` and `OMA` to the four corresponding checkouts. The script reads the two external histories by immutable commit. It checks a digest over every original and adapted Git blob before compiling. OpenAI’s source uses Lean 4.34.1. The port changes conditional and product lemma names and four tactic proofs for 4.33.1. Both OMA sources remain byte-identical. The three integration modules have the suffix `.lean.in` in this repository. The replay assigns each its ordinary module name. [Original formal proof](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/TraceReconstruction.lean) · [OMA input revision](https://github.com/lefttosolve2/open-math-agents/tree/ff4ff8b2738dc3175f9467444d5d7cf9f9101e38)

~~~sh
export FC NOTEBOOK OAI OMA
export TRACE_BUILD="$(mktemp -d)"
(cd "$FC" && lake env python3 - <<'PY'
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

oai_pin = "3344da59991ed94f9ba711217b29c1d760badfa6"
oma_pin = "ff4ff8b2738dc3175f9467444d5d7cf9f9101e38"
root = Path(os.environ["TRACE_BUILD"]).resolve()
notebook = Path(os.environ["NOTEBOOK"]).resolve() / "research/green"
root.mkdir(parents=True, exist_ok=True)
sources = {}
external_blobs = {}

def show(repo, revision, path):
    return subprocess.check_output(["git", "-C", os.environ[repo], "show", revision + ":" + path])

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def replace_once(text, before, after):
    assert text.count(before) == 1, before
    return text.replace(before, after)

def compatible(path, text):
    if not path.startswith("OAI/"):
        return text
    if path.endswith("/Metadata.lean"):
        old = "  rw [Real.cosh_eq]\n  ring_nf"
        text = replace_once(text, old, "  simp only [if_true,if_false,Nat.cast_zero,Nat.cast_one]\n" + old)
    if path.endswith("/InitialOracle.lean"):
        old = "        congr 1\n        funext a\n        split_ifs <;> simp [FiniteLaw.expect,FiniteLaw.total]"
        text = replace_once(text, old, old.replace("        funext a", "        apply congrArg M.reports.expect\n        funext a"))
    if path.endswith("/Energy.lean"):
        old = "Finset.prod_le_prod (s:=Finset.univ) (fun i _ =>"
        text = replace_once(text, old, old.replace("prod_le_prod ", "prod_le_prod' "))
    if path.endswith("/Shapes.lean"):
        old = "  apply Finset.prod_le_prod\n  intro j hj"
        text = replace_once(text, old, old.replace("prod_le_prod\n", "prod_le_prod (fun _ _ => Nat.zero_le _)\n"))
    for new_name, pinned_name in [
        ("Finset.prod_le_prod_of_subset_of_le_one₀", "Finset.prod_le_prod_of_subset_of_le_one"),
        ("Finsupp.mapDomain_apply_of_injective", "Finsupp.mapDomain_apply"),
        ("Finset.prod_le_prod₀", "Finset.prod_le_prod"),
        ("Finset.prod_le_one₀", "Finset.prod_le_one"),
    ]:
        text = text.replace(new_name, pinned_name)
    for new_name, pinned_name in [("dite_eq_left", "dif_pos"), ("dite_eq_right", "dif_neg"),
                                   ("ite_eq_left", "if_pos"), ("ite_eq_right", "if_neg")]:
        text = re.sub(r"\b" + new_name + r"\b", pinned_name, text)
    return text

def external(path, original):
    ported = compatible(path, original.decode()).encode()
    sources[path] = ported
    external_blobs[path] = [blob(original), blob(ported)]

def visit(module):
    path = module.replace(".", "/") + ".lean"
    if path in sources:
        return
    original = show("OAI", oai_pin, "lean/" + path)
    for dep in re.findall(r"^(?:public )?import ([\w.]+)", original.decode(), re.M):
        if dep.startswith("OAI."):
            visit(dep)
    external(path, original)

external("OMAReductions/R_Green92_green_92_variants_chase_lower_R1.lean",
         show("OMA", oma_pin, "reductions/Green92.green_92.variants.chase_lower.R1.lean"))
external("Green92CompleteTraceExistenceInput.lean",
         show("OMA", oma_pin, "proofs/Green92.green_92.variants.chase_lower.R1.H2.lean"))
visit("OAI.Probability.TraceReconstruction")
assert len(external_blobs) == 33
assert hashlib.sha256(json.dumps(external_blobs, sort_keys=True).encode()).hexdigest() == \
    "afc0bc1727bafdc0545c646a49394130645b386fc4c40231719f7bdc6b35963f"
for module in ["Green92ConfidenceConversion", "Green92UniformTraceEstimators",
               "Green92QuantitativeTraceTransfer", "Green92DeterministicTraceComparison",
               "Green92SuperpolynomialDeterministicTraces"]:
    path = module + ".lean"
    source = notebook / path
    if not source.is_file():
        source = notebook / (path + ".in")
    sources[path] = source.read_bytes()

env = dict(os.environ)
for key in ["LEAN_PATH", "LEAN_SRC_PATH"]:
    env[key] = os.pathsep.join([str(root), env[key]])
kernel_env = dict(env)
kernel_env["TRACE_REPLAY_PATH"] = kernel_env.pop("LEAN_PATH")
for path, data in sources.items():
    source = root / path
    source.parent.mkdir(parents=True, exist_ok=True)
    source.write_bytes(data)
    flags = ["-DautoImplicit=false"] if path.startswith("OAI/") else []
    subprocess.run(["lean", *flags, "--root=.", "-o", source.with_suffix(".olean"), path],
                   cwd=root, env=env, check=True)
    module = path[:-5].replace("/", ".")
    name = "Lean.Name.anonymous"
    for part in module.split("."):
        name = "(Lean.Name.str " + name + " " + json.dumps(part) + ")"
    replay = """import LeanChecker
#eval show IO Unit from do
  let some p ← IO.getEnv "TRACE_REPLAY_PATH" | throw (IO.userError "missing object path")
  Lean.initSearchPath (← Lean.findSysroot) (System.SearchPath.parse p)
  replayFromImports """ + name + "\n"
    subprocess.run(["lean", "--stdin"], input=replay, text=True, env=kernel_env, cwd=root, check=True)
PY
)
~~~

## Verification

A fresh directory was used to elaborate and kernel-replay all 38 modules on Lean 4.33.1. The five notebook modules supplied 24 named axiom reports. The 31 OpenAI and two OMA modules supplied another 41. All 65 reports matched on development objects, independent objects and the direct host comparison, using only axioms among `propext`, `Classical.choice` and `Quot.sound`. The comparison checked both trace definitions, the mask law, the two success predicates, both minima, the parameters of the quantitative theorem, the literal Green main and Chase propositions, the finite factor 40 and both all-length conclusions. The pinned Formal Conjectures source inventory contained 282 sources and 1,410 object components. Independent replay log SHA-256: `b87f2f5f297ce4f962ade62bde1f9960485ed1b12c369b7e48a27e88d294f04f`.
