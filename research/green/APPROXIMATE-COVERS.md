# Green 33 · approximate cyclic sum covers and same-prime repair

Green 33 is equivalent to finding cyclic sets of size `(√2+o(1))√M` that cover all but `o(M)` residues by two-element sums. The moduli tend to infinity. The same criterion works when every representation must use distinct elements, or when the defect counts excess unordered representations. An approximate seed can yield a full basis at a **different** modulus. The existence of such a sequence remains open. [Lean proof](Green33ApproximateCovers.lean) · [Green, Problem 33](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=18) · [Pinned DeepMind declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

## A certificate from one finite set

Let `A ⊆ Z/M` have `k` elements, and let `e` count the residues missing from sums of **distinct** elements. Write `S` for the common limiting maximal order divided by the square of the size budget for ordinary and strict cyclic covers. Then `finite_certificate` gives

```text
M ≤ S (k + 2√e)².
```

The ratios `M/(k+2√e)²` over all finite seeds have supremum exactly `S`. At `e=0` this recovers the strict seed ratio `M/k²`, whose supremum is already `S`. The coefficient 2 comes from the digit construction below. Its optimality among all repairs is open here. [Maximal orders and the definition of S](MAXIMAL-ORDERS.md)

For widths `Q = sℓ+1`, with `s = k! M`, the Chinese remainder theorem identifies the lifted group with `Z/Q² × Z/M`. Put a progression of length `s+Q` at each seed label. Two different labels fill the entire layer over their sum. To cover the other layers, take `L=⌊Q√e⌋+1` low digits at label zero and multiples of `L` below or equal to `Q²` at each missing label. Euclidean division represents every coordinate. The repair uses at most `2Q√e+e+1` elements. Thus `approximate_lifts` produces a complete ordinary cyclic basis modulo `MQ²` with size at most `(k+2√e)Q+ks+e+1`. Divide by the width and use the maximal-order limit. [Progression-pair lemma](STRICT-COVER-LIFT.md)

## Missing residues and excess pairs

For each occupied residue with `t` unordered representations, charge `t−1`. Their sum is the excess `D`, and `H` denotes the number of holes. Double summands contribute once in the ordinary convention. The exact identities in `pair_balances` are

| Convention | Total unordered pairs | Balance |
| --- | --- | --- |
| Distinct elements | `k(k−1)/2` | `D−H = k(k−1)/2−M` |
| Diagonals allowed | `k(k+1)/2` | `D−H = k(k+1)/2−M` |

At the proposed size, dividing either balance by `M` gives a difference tending to zero. The two hole counts differ by at most `k=o(M)`. These comparisons hold on the same sequence of seeds. Excess measures linear mass above one, so a residue with large multiplicity can still make a substantial contribution to quadratic energy. [Hereditary energy bound](HEREDITARY-TAIL.md)

Erdős and Freud call an integer set quasi-Sidon when its pair sums take asymptotically as many distinct values as there are unordered pairs. Here the excess condition makes the cyclic seeds quasi-Sidon in that sense, with sums taken modulo the ambient order. Their interval problem has a different ambient set and requires care when passing between the two sumsets. [Erdős–Freud](https://www.sciencedirect.com/science/article/pii/0022314X9190083N)

The building blocks are the notebook’s strict-seed lift and the Graham–Sloane order limit. Haanpää studies exact finite ordinary and strict covers. Bevan, Erskine and Lewis construct large circulants with prescribed diameter. Xu and Zhou study lattice packings by Lee spheres at density `|S(n,r)|/(|S(n,r)|+1)`, with disjoint spheres. These comparisons do not establish priority for the approximate-cover criterion. [Haanpää](https://cs.uwaterloo.ca/journals/JIS/VOL7/Haanpaa/haanpaa.html) · [Bevan–Erskine–Lewis](https://arxiv.org/abs/1506.04962) · [Xu–Zhou](https://arxiv.org/abs/2210.03361)

The statements `green_iff_approximate` and `green_iff_pairExcess` use the pinned Green 33 predicate on the left, including its absolute error and frequent positive moduli. Both conventions are available through the Boolean argument. All twelve public theorems print only `propext`, `Classical.choice` and `Quot.sound`. Codex assisted with the proofs. [Replay instructions](../README.md#replay)

## Green’s prime-modulus question

Ben Green asks whether infinitely many primes $p$ admit a set of $(\sqrt2+o(1))\sqrt p$ residues whose ordinary two-sums cover the whole group. This is the prime variant in the comments on Problem 33. The notebook reduces it to finding sets $A\subseteq\mathbb Z/p\mathbb Z$ on unbounded primes satisfying
\[
 |A|\le(\sqrt2+o(1))\sqrt p,\qquad
 |(\mathbb Z/p\mathbb Z)\setminus(A+A)|
    =o\!\left(\sqrt p\,\frac{\log p}{\log\log p}\right).
\]
A repair adds $o(\sqrt p)$ residues to each witness **at its original prime** and gives a representation by two distinct elements for every residue. The criterion holds on any prescribed set of moduli, including the unrestricted set in the pinned declaration. Existence at the coefficient $\sqrt2$ remains open. [Green, Problem 33, p. 18](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=18) · [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean) · [Prime and unrestricted equivalences](Green33PrimeRepairEndpoint.lean.in)

### Repair on one modulus

Write $q$ for the order, $k=|A|$, $h=q-|A+A|$, and $w(q)=\log\log q/\log q$. There is an absolute $K>0$ such that, for all sufficiently large $q$ and every $A$, a set $S\supseteq A$ is a strict two-basis in the same group and satisfies
\[
 |S|\le k+K w(q)(\sqrt q+h+k).
\]
The finite construction includes both the $h$ ordinary holes and every possible diagonal $2a$ in a target set $E$, so $e=|E|\le h+k$. Lift $E$ to the positive representatives in $[1,q]$. Taking $n=\max(q,e^2)$ makes the $e$ representatives eligible for the Alon–Bukh–Sudakov integer small-basis theorem. That theorem gives a finite $B\subseteq\mathbb Z$ with the representatives of $E$ inside $B+B$ and $|B|\le Cw(n)\sqrt n$. Since $q\le n\le q^2$, one has $w(n)\le2w(q)$ for large $q$, and $\sqrt n\le\sqrt q+h+k$. [Integer small-basis theorem and proof](https://www.cs.tau.ac.il/~nogaa/PDFS/dkakeya2.pdf) · [Pinned Erdős 806 quantitative variant](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/806.lean) · [Cardinality estimates](Green33PrimeSparseRepairBound.lean)

Add the reductions of $B+1$ and $B-1$ to $A$. For $c+d=x$, the choices $(c+1,d-1)$ and $(d+1,c-1)$ both sum to $x$. If both pairs had equal summands, then $4=0\pmod q$. Thus $q>4$ suffices, including even composite orders. Outside $E$, the original set already supplies two distinct summands. The quantitative input and the strict two-sum counting lower bound give the stated equivalence for each prescribed family of orders. [Finite strict repair](Green33PrimeStrictPatch.lean) · [Uniform criterion](Green33PrimeSparseCriterion.lean) · [Strict counting bound](Green33StrictReduction.lean)

### Sources and replay

The integer covering theorem is due to Alon, Bukh and Sudakov. The proof input is the unchanged Lean source in Open Math Agents' shorter proof by yhay81, following dk8827's earlier merged proof. The Open Math Agents reduction starts with full bases and replaces the square-root condition by an integer cardinality estimate. Its first step proves the analytic implication. The present criterion allows missing residues, retains the original prime and repairs every diagonal. [Exact Lean input](https://github.com/lefttosolve2/open-math-agents/blob/b1c1a78f3b54ba6a41321b24cc5452b43e12acb1/proofs/Erdos806.erdos_806.variants.alon_bukh_sudakov.lean) · [Shorter proof](https://github.com/lefttosolve2/open-math-agents/pull/47125) · [Earlier proof](https://github.com/lefttosolve2/open-math-agents/pull/2017) · [Green 33 host reduction](https://github.com/lefttosolve2/open-math-agents/pull/116452) · [Analytic step](https://github.com/lefttosolve2/open-math-agents/pull/160939)

For the three notebook modules, run the focused replay from the pinned Formal Conjectures Lake environment. For the unconditional bridge, stage the unchanged external source above as `Green33AlonBukhSudakovInput.lean`, and stage `Green33PrimeRepairEndpoint.lean.in` as `Green33PrimeRepairEndpoint.lean`. Compile the pinned Erdős 806 and Green 33 host modules and the staged sources, then kernel-replay each exact module name. The bridge uses the type of the upstream Green 33 statement. Its proof and the instantiated prime results depend only on `propext`, `Classical.choice` and `Quot.sound`.

```sh
(cd "$FC" && lake env python3 "$runner" Green33PrimeStrictPatch Green33PrimeSparseRepairBound Green33PrimeSparseCriterion)
```

The independent replay checked nine modules on Lean 4.33.1, including both original DeepMind hosts, the unchanged Open Math Agents input and the final bridge. All 87 named reports used only standard axioms. The qualification SHA-256 is `676d67790ef2b7aabc0eac25a0cad310ba81e4808424e7f832612926a57d402a`.

To replay the bridge with the external proof from its recorded revision, start in the notebook root with `FC` pointing to the pinned Formal Conjectures checkout. The temporary directory holds only sources and compiled objects for this replay.

```bash
nb="$PWD"
stage=$(mktemp -d)
green="$nb/research/green"
for mod in Green33StrictCoverLift Green33StrictReduction Green33PrimeStrictPatch \
           Green33PrimeSparseRepairBound Green33PrimeSparseCriterion; do
  cp "$green/$mod.lean" "$stage/" || exit 1
done
cp "$green/Green33PrimeRepairEndpoint.lean.in" "$stage/Green33PrimeRepairEndpoint.lean" || exit 1
source_url=https://raw.githubusercontent.com/lefttosolve2/open-math-agents/b1c1a78f3b54ba6a41321b24cc5452b43e12acb1/proofs/Erdos806.erdos_806.variants.alon_bukh_sudakov.lean
curl -fsSL "$source_url" -o "$stage/Green33AlonBukhSudakovInput.lean" || exit 1
test "$(git hash-object "$stage/Green33AlonBukhSudakovInput.lean")" = 8c90a9218be8052e69ff178abbc200da2a7dddec || exit 1
(
  cd "$FC" &&
  lake build FormalConjectures/ErdosProblems/806.lean:olean FormalConjectures/GreensOpenProblems/33.lean:olean &&
  lake env python3 - "$stage" "$nb/scripts/replay-research" <<'PY'
import os, runpy, subprocess, sys
from pathlib import Path

stage = Path(sys.argv[1]).resolve()
sources = [stage / (name + ".lean") for name in (
    "Green33StrictCoverLift", "Green33StrictReduction", "Green33PrimeStrictPatch",
    "Green33PrimeSparseRepairBound", "Green33PrimeSparseCriterion",
    "Green33AlonBukhSudakovInput", "Green33PrimeRepairEndpoint",
)]
paths = [stage, *(Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep))]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
for source in sources:
    subprocess.run(["lean", "-o", source.with_suffix(".olean").name, source.name],
                   cwd=stage, env=env, check=True)
runpy.run_path(sys.argv[2])["replay_kernel"](sources, env)
PY
)
```
