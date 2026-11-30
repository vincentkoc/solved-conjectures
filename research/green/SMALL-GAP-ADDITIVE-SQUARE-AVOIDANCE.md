# Optimal gaps for the six-state Green 15 substitution

There is an $8$-Lipschitz function $f:\mathbb N\to\mathbb Z$ with three-term-progression-free graph. Adding $9n$ gives a strictly increasing witness whose consecutive increments take **exactly** the eleven values
$$\{1,2,3,5,6,9,12,13,15,16,17\}.$$
Both constants are sharp within the family $tG(n)+hn+v(u(n))$, where $t,h\in\mathbb Z$, $v$ is any integer-valued function on the six letters, and $G,u$ are the height and state of the Kohlmeyer–Kruer substitution. Any such progression-free readout has increment diameter at least 16. The least possible Lipschitz constant in this family is 8, and the least possible largest positive increment in a strictly increasing readout is 17.

## Construction and scope

Kohlmeyer and Kruer proved the existence assertion with a strictly increasing function of largest increment 125 (Proposition 2.3). The independently published OMA formalization of their construction gives a Lipschitz certificate of 136. Shallit gives an additive-square-free word on six integer letters in a different construction. The present eleven-letter word improves the increment bound for this substitution. The optimality proof covers the stated integer readouts only. [Kohlmeyer–Kruer paper](https://github.com/JENW1N/complete-math-solutions/blob/caa0b07847cc94a071215de82036be4b5805ee0c/papers/Green15-Kohlmeyer-Kruer.pdf), [Shallit](https://arxiv.org/abs/2611.24441), [OMA original formalization](https://github.com/lefttosolve2/open-math-agents/pull/6014), [OMA proof used here](https://github.com/lefttosolve2/open-math-agents/pull/91886)

Set $v=(0,1,1,9,9,10)$ in the published letter order and put $f(n)=3G(n)+v(u(n))$. If $i+k=2j$ and $f(i)+f(k)=2f(j)$, the height defect $D=G(i)-2G(j)+G(k)$ satisfies $3D=2v(u(j))-v(u(i))-v(u(k))$, hence $|D|\le7$. The published reachability theorem bounds the possible states of this triple. The new finite check eliminates every nonconstant midpoint with the required defect. Consecutive letters alternate between the two outer letters and the other four. The sixteen allowed oriented pairs give precisely the centered increments $-8,-7,-6,-4,-3,0,3,4,6,7,8$. All eleven occur by step 83. Equality of the sums of consecutive blocks of the same length is exactly a midpoint of the prefix-sum graph.

For optimality, suppose all increments of some readout lie in an integer interval $[l,l+15]$. Six actual adjacent-letter pairs force $-2\le t\le2$ and $|v(5)-v(0)-3t|\le15$. Forty-eight explicit triples of cuts, using only states 0 and 5, cover these finitely many possibilities. For at least one triple the second difference of the readout is zero. The height multiplier, all four inner tags and the integer shear are unrestricted in this argument. The obstruction needs only the initial 225 cuts. The Lean bound locates a progression within the first 256 cuts.

## Lean declarations and replay

`Green15SeventeenPositiveGaps.constant_eight` establishes the [pinned Green 15 declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/15.lean) with the explicit Lipschitz constant. The same namespace contains `positive_graph`, `positive_increasing` and `positive_range`. The lower bounds are `Green15OptimalSubstitutionGaps.diameter` and `constant_lower`. The host comparison checks the finite-length graph predicate and the original domain, codomain and Lipschitz hypotheses.

The files ending in `.lean.in` use the unmodified published reachability proof under a unique module name. From the notebook root, with `FC` set to the pinned Formal Conjectures checkout, the following commands reconstruct the inputs and replay the proof. [Exact external source](https://github.com/lefttosolve2/open-math-agents/blob/ad1d6ab85d8aec0c81302296592e94943cfaa056/proofs/Green15.green_15.lean)

```sh
set -eu
work=$(mktemp -d)
curl -fsSL https://raw.githubusercontent.com/lefttosolve2/open-math-agents/ad1d6ab85d8aec0c81302296592e94943cfaa056/proofs/Green15.green_15.lean \
  -o "$work/Green15PublishedReachability.lean"
test "$(git hash-object "$work/Green15PublishedReachability.lean")" = c6594dfa996de6cdcb8e6e9102dd162940b6a27e
for n in Green15SmallGapReadout Green15IntegralGraphTriples Green15SeventeenPositiveGaps Green15BoundedCutEvaluation Green15OuterCutObstructions Green15ThreePointGraphObstruction Green15OptimalSubstitutionGaps
do
  src="research/green/$n.lean"
  if [ -f "$src.in" ]; then src="$src.in"; fi
  cp "$src" "$work/$n.lean"
done
cat > "$work/check.lean" <<'LEAN'
import LeanChecker
#eval show IO Unit from do
  let some p ← IO.getEnv "RESEARCH_REPLAY_PATH" | throw (IO.userError "missing path")
  let some n ← IO.getEnv "RESEARCH_REPLAY_MODULE" | throw (IO.userError "missing module")
  Lean.initSearchPath (← Lean.findSysroot) (System.SearchPath.parse p)
  replayFromImports (.str .anonymous n)
LEAN
(cd "$FC" && lake env sh -eu -c '
  work=$1
  shift
  export LEAN_PATH="$work:$LEAN_PATH"
  for n do
    lean --root="$work" -o "$work/$n.olean" "$work/$n.lean"
    RESEARCH_REPLAY_PATH="$LEAN_PATH" RESEARCH_REPLAY_MODULE="$n" \
      env -u LEAN_PATH lean "$work/check.lean"
  done
' _ "$work" Green15PublishedReachability Green15SmallGapReadout Green15IntegralGraphTriples Green15SeventeenPositiveGaps Green15BoundedCutEvaluation Green15OuterCutObstructions Green15ThreePointGraphObstruction Green15OptimalSubstitutionGaps)
```

Lean 4.33.1 independently rebuilt and kernel-replayed the seven new modules and compared all 43 named axiom reports with the development objects and exact host comparison. The external input had a separate cold kernel replay and 43 named reports, including the reachability theorem and original solution. All reports used only standard axioms. The pinned inventory covered 282 upstream sources and 1,410 object components. The external replay log SHA-256 is `62e9dfc1040fa60686970f7f64213f43c49fc3b7b174c241c06eba59da25d12e`. The new proof's replay log SHA-256 is `1cf94b12a118b8a7313432dc8356498431d047b9a23e90f0a439f96c1973c4c3`.
