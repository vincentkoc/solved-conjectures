# A stretched exponential lower bound for Green 25

For every fixed \(0<b<1/12\), put \(w_b(N)=\exp((\log N)^b)\). If \(1\le k(N)\le N\) eventually and \(k(N)=O(w_b(N))\), then every partition of \([1,N]\) into exactly \(k(N)\) nonempty classes has at least \(N/10\) distinct monochromatic restricted sums for all sufficiently large \(N\). Taking \(b=1/13\) fills the answer slot in the pinned lower-bound question. The optimal colour budget in the main question remains open. [Explicit answer](Green25ExplicitLowerBound.lean.in) · [pinned Green 25](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/25.lean)

## Missing doubles

Write \(U=\bigcup_i(A_i\mathbin{\hat+}A_i)\), with distinct summands. For any chosen set of centres \(S\subseteq[1,N]\), let \(D=\{x\in S:2x\notin U\}\). Each \(A_i\cap D\) is free of nontrivial three-term progressions. Indeed, for \(a,b,c\) in this set with \(a+c=2b\) and \(a\ne c\), the endpoints certify \(2b\in U\). Summing over the parts gives
\[
 |D|\le k\,r_3(S),\qquad |U\cap 2\!\cdot\!S|+k\,r_3(S)\ge |S|.
\]
Here \(r_3(S)\) is the maximum cardinality of a progression-free subset of \(S\), and \(2\!\cdot\!S=\{2x:x\in S\}\). For the full interval, the sufficient finite condition is \(10k\,r_3(N)\le9N\). The Lean proof relates the mathlib extremum on the interval to the exact extremum used in Erdős 3. [Local estimate](Green25MissingDoubles.lean) · [interval and partition criterion](Green25MonochromaticRothBound.lean) · [pinned Erdős 3](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/3.lean)

The Kelley–Meka estimate gives a \(c>0\) with \(r_3(N)\le N\exp(-c(\log N)^{1/12})\) eventually. Consequently, for each \(t<c\), even \(O(\exp(t(\log N)^{1/12}))\) colour classes leave only \(o(N)\) of the \(N\) doubles unrepresented. This applies to every sequence of partitions. The unknown positive \(c\) disappears from the explicit witness by taking a smaller exponent. [Kelley and Meka](https://arxiv.org/abs/2302.05537) · [analytic estimates](Green25LowerGrowthWitness.lean) · [general Roth transfer](Green25KelleyMekaTransfer.lean)

Erdős, Sárközy and Sós proved a stronger error estimate for fixed \(k\) by finding a Hilbert cube in the missing set. Green records the resulting growing-colour regime \(k\ll\log\log N\). Kitamura’s construction gives failure at \(\lceil N^{23/40}\rceil\) colours for all sufficiently large \(N\). The transfer here addresses the lower side. Kelley and Meka supplied the Roth estimate. The checked Lean input is the OMA port of the plby proof, built on the LeanAPAP and AddCombi work credited in its source. [Erdős–Sárközy–Sós, Theorem 1](https://combinatorica.hu/~p_erdos/1989-14.pdf) · [Green, Problem 25](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=15) · [Kitamura’s upper bound](https://github.com/KitaKen1/green-25-upper-bound/tree/3a54a688dfc4d7b9c8990bbaeb1a124c075454e4) · [fixed-colour formalization](https://github.com/lefttosolve2/open-math-agents/pull/2925) · [Kelley–Meka formalization and credits](https://github.com/lefttosolve2/open-math-agents/pull/3227)

## Replay

Use Lean 4.33.1 at the Formal Conjectures pin above. Set `FC`, `NOTEBOOK` and `OMA` to the corresponding Git checkouts. The four ordinary notebook modules contain the transfer. The fifth module specializes it to the independently replayed OMA source. Materialize both inputs in a disposable directory.

```sh
work=$(mktemp -d)
git -C "$NOTEBOOK" archive HEAD research scripts/replay-research | tar -x -C "$work"
proof=proofs/Erdos3.erdos_3.variants.kelley_meka.lean
revision=d1dd38d87ef1633bbcaeb38e2b64ea29445e92a6
test "$(git -C "$OMA" rev-parse "$revision:$proof")" = 84557ab46951cb6881c6d151b7837fd6b7778be7
git -C "$OMA" show "$revision:$proof" > "$work/Green25PublishedKelleyMeka.lean"
cp "$work/research/green/Green25ExplicitLowerBound.lean.in" \
   "$work/research/green/Green25ExplicitLowerBound.lean"
(cd "$FC" && lake env lean --root="$work" -DmaxHeartbeats=0 -DmaxRecDepth=10000 \
   -o "$work/Green25PublishedKelleyMeka.olean" "$work/Green25PublishedKelleyMeka.lean")
(cd "$FC" && lake env sh -c 'export RESEARCH_REPLAY_PATH="$1:$LEAN_PATH"
  unset LEAN_PATH
  exec lean --stdin' _ "$work") <<'LEAN'
import LeanChecker
#eval show IO Unit from do
  let some path ← IO.getEnv "RESEARCH_REPLAY_PATH" | throw (IO.userError "missing replay path")
  Lean.initSearchPath (← Lean.findSysroot) (System.SearchPath.parse path)
  replayFromImports `Green25PublishedKelleyMeka
LEAN
(cd "$FC" && lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$1:$LEAN_SRC_PATH"
  exec python3 "$1/scripts/replay-research" Green25ExplicitLowerBound' _ "$work")
```

## Verification

Lean 4.33.1 independently rebuilt and kernel-replayed the five new modules. All 24 named reports matched on the development objects, independent objects and host comparison. The unmodified external Kelley–Meka source was independently compiled and replayed, with four standard named reports. All reports used only axioms among `propext`, `Classical.choice` and `Quot.sound`. The comparison replaced the exact answer constant in the type of `Green25.green_25.lower` and checked definitional equality with `Green25ExplicitLowerBound.resolved`. It checked the restricted sum, partition, Roth extremum and Kelley–Meka input against the pin. The input inventory covered 283 upstream sources and 1,415 object components. Enumeration over all 5,295 partitions of intervals up to size eight checked 1,187,042 choices of centre set.
