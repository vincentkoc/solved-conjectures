# Subgroup restriction of Green's kernel bodies

Let \(H\) be any subgroup of a finite abelian group \(G\). Restricting functions to \(H\) maps each of Green's two real convex bodies **onto** its namesake in \(H\). Extending a coefficient vector on \(H\) by zero preserves both support values exactly. This holds for nonsplit extensions.

For any additive isomorphism \(e:\mathbb Z/3\mathbb Z\to H\), use the coefficients \(-1,-3,3\) at \(e(0),e(1),e(2)\), respectively, and zero elsewhere. The restricted support value in \(G\) is at most \(183095/30000\), and the full support value exceeds that same number. Cauchy's theorem gives a three-point separating functional for every finite abelian group of order divisible by three. The numerical certificate for the order-three group is the existing published proof. [Pinned definitions and original questions](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/57.lean) · [Published three-point certificate](https://github.com/mo271/formal-conjectures/blob/f5afe85e1e02611f63c32ae041b33c67b7938cba/FormalConjectures/GreensOpenProblems/57.lean#L1071) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1662)

## Two directions of restriction

Choose a representative \(r_i\) for each coset. To restrict an ambient kernel at \(g\in H\), fix the cosets of the first and third variables, writing them \(r_i+a,r_j+c\). The middle variable is \(g-a-c-r_i-r_j\). For fixed \(i,j\), translating the arguments produces a subgroup kernel. A third factor depending only on the sum of its two arguments retains that property, since the sum becomes \(a+b-r_j\) in subgroup coordinates. The normalized coset average is a real convex combination.

For surjectivity, put \(u(x)=x-r_{[x]}\) and \(v(s)=s+r_{[-s]}\). Both take values in \(H\). If \(x+y+z=g\in H\), then \(v(x+y)=g-u(z)\) and \(v(y+z)=g-u(x)\). Thus \((y,z)\) recovers the subgroup pair \((g-u(x)-u(z),u(z))\) by computing \(v(y+z)-u(z)\) from its two inputs. The pair \((x,y)\) gives \((u(x),g-u(x)-u(z))\) by the same identity. These formulas lift every bounded subgroup generator. A sum-dependent third factor lifts to \(h(v(x+y))\). Each pair of subgroup coordinates has the same number of ambient preimages, so the normalized averages agree.

## Declarations

* `Green57RestrictedKernelBodies.image_full` and `image_restricted` give the two image equalities for the pinned `Green57.Φ` and `Green57.Φ'`.
* `Green57SubgroupSupportTransfer.full_value` and `restricted_value` give exact support equalities. `Green57PrimeOrderWitness.witness` transports any coefficient vector on a prime-order cyclic group, with no strict-gap hypothesis.
* `Green57ThreePointSeparators.prescribed`, `sparse_separator` and `different` apply the published order-three certificate. The result leaves groups of order coprime to three outside the cardinality criterion.

## Replay

The ten ordinary notebook modules replay from the pinned Lean 4.33.1 checkout with the notebook runner. From the notebook root, set `runner="$PWD/scripts/replay-research"`, then run `(cd "$FC" && lake env python3 "$runner" Green57PrimeOrderWitness)`. The final `.lean.in` also needs the archived certificate. The original uses Lean 4.27. The following reconstruction preserves its definitions and numerical data, isolates its namespace, removes legacy question metadata, spells out real linearity, and reuses the original `Uhat` bound for the definitionally equal `Vhat`. The recorded source hashes fix both versions. From the notebook root, with `FC` pointing to the pinned Formal Conjectures checkout:

```sh
set -eu
work=$(mktemp -d)
curl -fsSL https://raw.githubusercontent.com/mo271/formal-conjectures/f5afe85e1e02611f63c32ae041b33c67b7938cba/FormalConjectures/GreensOpenProblems/57.lean -o "$work/original"
test "$(git hash-object "$work/original")" = ab103df42cfb91c16a9c083b751a25f7c137db80
python3 - "$work" <<'PY'
from pathlib import Path
import sys
d=Path(sys.argv[1])
raw=(d/'original').read_bytes()
s=raw.decode();s=s.replace('import FormalConjectures.Util.ProblemImports','import Mathlib').replace('namespace Green57\n','namespace Green57ArchivedCertificate\n').replace('end Green57\n','end Green57ArchivedCertificate\n').replace('@[category research solved, AMS 5 11]\n','').replace('@[category research open, AMS 5 11]\n','').replace('answer(True)','True').replace('answer(False)','False')
s=s.replace('Green57.','Green57ArchivedCertificate.')
s=s.replace('by norm_num[add_sub_add_comm _, Finset.sum_add_distrib, mul_add]', 'by intro x y; simp [functional, mul_add, Finset.sum_add_distrib]')
s=s.replace('by norm_num[mul_left_comm, mul_sub, Finset.mul_sum]', 'by intro c x; simp [functional, Complex.real_smul, mul_left_comm, ← Finset.mul_sum, mul_sub]')
i=s.index(' := by\n',s.index('lemma Vhat_norm_sq_le_9 '));j=s.index('\nlemma inner_sum_eq ',i)
s=s[:i]+' :=\n  Uhat_norm_sq_le_9 f2 z hf2\n'+s[j:]
(d/'Green57ArchivedCertificate.lean').write_text(s)
PY
test "$(git hash-object "$work/Green57ArchivedCertificate.lean")" = 2c1063ea7d1c5a3e1200b6a109371ce4e661bda6
modules="Green57SubgroupKernelCoordinates Green57PairKernelExtensions Green57SubgroupFibreAverages Green57SubgroupBaseExtension Green57CosetKernelSlices Green57ConvexCosetAverages Green57RestrictedKernelBodies Green57EquivariantKernelImages Green57SubgroupSupportTransfer Green57PrimeOrderWitness Green57ThreePointSeparators"
for n in $modules; do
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
  work=$1; shift
  export LEAN_PATH="$work:$LEAN_PATH"
  for n do
    lean --root="$work" -o "$work/$n.olean" "$work/$n.lean"
    RESEARCH_REPLAY_PATH="$LEAN_PATH" RESEARCH_REPLAY_MODULE="$n" \
      env -u LEAN_PATH lean "$work/check.lean"
  done
' _ "$work" Green57ArchivedCertificate $modules)
```

The independent run compiled and replayed all eleven new modules. All 59 named declarations matched the development axiom audit. The archived certificate separately passed its own fresh kernel replay and 104 named reports. The host comparison checked both original theorem types and the definitions of the kernel, bounded generating families, convex bodies, functional and support function. Every named declaration uses only axioms among `propext`, `Classical.choice` and `Quot.sound`. The pinned upstream inventory covered 282 sources and 1,410 object components. External certificate replay SHA-256: `3825b69bd8be6a7f86e37337d6455f26f79ca3e47490b56338ec0cd3ca2da3d8`. Notebook replay SHA-256: `768042f11217bbaa21f66b14b3610ef87cba094a5ae40af2242d48431cbc46d8`.
