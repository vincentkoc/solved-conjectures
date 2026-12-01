# Finite error in the minimum overlap problem

Let $M(n)$ be the least possible maximum, over signed integer lags $d$, of the number of ordered pairs $(a,b)$ with $a-b=d$, when $A$ and $B$ partition $[1,2n]$ into equal parts. Write $\mu=\lim_{n\to\infty}M(n)/n$. For every $n\ge1$,

$$
0\le M(n)-n\mu\le 6\sqrt n+2+4\sqrt{n\bigl(1+\log(4n+3)\bigr)}.
$$

In particular $M(n)/n$ approaches $\mu$ from above with error $O(\sqrt{\log(n+1)/n})$. The bound applies to the unrestricted minimum. The value of $\mu$ remains open. `Erdos36MinimumOverlapRate.quotient_error` uses the host's literal quotient. `literal_exists_with_rate` strengthens its existence variant, retaining the strict numerical cutoff through Haugland's separate bound. [Pinned declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/36.lean)

## A finite comparison between two scales

Take positive integers $n,L,K$ and $\varepsilon\ge0$ such that $(4n+3)\exp(-\varepsilon^2/(4n))<1$. Then

$$
M(n)\le M(nL)/L + 4n/K + 2K + 2\varepsilon.
$$

To prove this, start from a minimizing fine partition and translate its first position to zero. Assign coarse cell $i$ the fraction of the $KL$ fine positions starting at $iL$ that belong to $A$. The fine sets are empty outside their original interval. Moving both window starts by a common residue $0\le r<L$ changes the product of their two colour fractions by at most $2/K$. For fixed window offsets $a,b$, each coarse start and common residue give a distinct fine pair of the same lag $dL+a-b$. Summing and averaging bounds the coarse edge total by $M(nL)/L+4n/K$. At most $K$ coarse cells meet the right boundary. Replacing the fine $B$ fraction by the complement of the $A$ fraction costs at most $K$ per lag, and the total $A$ mass differs from $n$ by at most $K$.

Ian Qvist's simultaneous rounding argument supplies a sample whose count error and all nonzero lag errors are bounded by $\varepsilon$. Its exact cardinality imbalance is at most $K+\varepsilon$. Restoring the two equal colour sizes costs at most that imbalance at each signed lag. This gives the finite comparison, including the zero lag where disjointness gives zero overlap. Send $L$ to infinity at fixed $n$, take $K=\lceil\sqrt n\rceil$ and $\varepsilon=2\sqrt{n(\log(4n+3)+1)}$. The lower estimate follows from the infimum description of the known limit. [Qvist's Lean proof and Haugland certificate](https://github.com/lefttosolve2/open-math-agents/pull/2921)

Haugland's work gives the continuous comparison and numerical upper bounds. The notebook uses the OMA proof of convergence, matching concentration, exact balancing and the numerical certificate. Its additional estimate runs from an arbitrary fine minimizer back to a prescribed coarse size, uniformly in the fine scale. [Haugland, 1996](https://doi.org/10.1006/jnth.1996.0064) · [Haugland, 2016](https://arxiv.org/abs/1609.08000)

## Replay

Set `FC` to the pinned Formal Conjectures checkout, `OMA` to an Open Math Agents checkout containing the donor commit and `notebook` to this note's directory. The source appendix exposes five original private helpers through namespace exports. It adds no mathematical declaration. Materialize the three supplemental `.lean.in` modules beside the other notebook sources. The script uses a fresh replay directory and leaves its objects available for inspection.

~~~sh
export OMA notebook
(cd "$FC" && lake env python3 - <<'PY'
import hashlib, json, os, subprocess, tempfile
from pathlib import Path
root = Path(tempfile.mkdtemp(prefix="minimum-overlap-rate-"))
notebook = Path(os.environ["notebook"]).resolve()
revision = "3538341b150031f499f6fbe56b4f29251913591d"
path = "proofs/Erdos36.minimum_overlap.variants.upper.haugland_2022.lean"
raw = subprocess.check_output(["git","show",revision+":"+path], cwd=os.environ["OMA"])
assert hashlib.sha256(raw).hexdigest() == "c8601179074c5f78f83d283e0e5387fbb2a378b8d1257cdf5e118f318f21a881"
donor = "Erdos36HauglandRoundingInput"
data = raw + "\nnamespace Erdos36HauglandAccess\nexport OverlapLimit (shiftDown overlap_shiftDown exists_min_partition finite_bound bdd_overlap)\nend Erdos36HauglandAccess\n".encode()
assert hashlib.sha256(data).hexdigest() == "0af3899ef03bbc5c94976945fdde69e302991269fb577d0b18e94d461b8cb73c"
(root / (donor + ".lean")).write_bytes(data)
names = ["Erdos36MovingWindowWeights","Erdos36CommonResidueCount","Erdos36SmoothedLagComparison","Erdos36CoarseColourMass","Erdos36BoundaryDeficit","Erdos36BalancedProfileRounding","Erdos36ReverseScale","Erdos36MinimumOverlapRate"]
env = dict(os.environ)
for key in ["LEAN_PATH", "LEAN_SRC_PATH"]:
    env[key] = os.pathsep.join([str(root),env[key]])
check_env = dict(env)
check_env["OVERLAP_REPLAY_PATH"] = check_env.pop("LEAN_PATH")
for module in [donor,*names]:
    target = root / (module + ".lean")
    if module != donor:
        source = notebook / target.name
        if not source.is_file():
            source = notebook / (target.name + ".in")
        target.write_bytes(source.read_bytes())
    subprocess.run(["lean","--root=.","-o",target.with_suffix(".olean"),target.name],
                   cwd=root,env=env,check=True)
    proof = """import LeanChecker
#eval show IO Unit from do
  let some p ← IO.getEnv "OVERLAP_REPLAY_PATH" | throw (IO.userError "missing object path")
  Lean.initSearchPath (← Lean.findSysroot) (System.SearchPath.parse p)
  replayFromImports (.str .anonymous """ + json.dumps(module) + ")\n"
    subprocess.run(["lean","--stdin"],input=proof,text=True,cwd=root,env=check_env,check=True)
PY
)
~~~

The independent run rebuilt and kernel-replayed eight notebook modules and one external module on Lean 4.33.1. It matched 35 named notebook axiom reports and 51 donor reports, allowing only `propext`, `Classical.choice` and `Quot.sound`. The comparison checked the pinned quotient, the literal existence variant, the finite reverse inequality and the all-size error. Exact arithmetic on all 17,576 balanced words of lengths 2 through 16 tested 233,656 coarse profiles and 3,902,488 signed lags, including windows longer than the entire word. Independent receipt SHA-256 `d6611f0902e4a59704cd1d76f3f2c525e13b9c0c91efd4472c19cc9fdc3b830c`.
