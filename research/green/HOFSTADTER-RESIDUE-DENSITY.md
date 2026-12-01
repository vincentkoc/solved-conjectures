# Hofstadter's set in residue classes

Start with \(\{2,3\}\) and close under \(x,y\mapsto xy-1\) for **distinct** members \(x,y\). Let \(S\) denote the union of the finite stages. For every positive modulus \(M\) and every \(y\), the part of \(S\) congruent to \(y\bmod M\) has positive lower asymptotic density exactly when \(3\nmid M\) or \(y\not\equiv1\bmod3\). Every other class is empty. Lower density here is measured among all natural numbers. The positive lower bound can depend on the class and modulus.

The pinned Green 63 entry points to Erdős 424. Samuel Korsky established positive lower density for the full set. The published Lean source credits the informal proof to Korsky and ChatGPT 5.6 Pro and the formalization to Boris Alexeev and Codex. The residue-class theorem below uses their theorem after identifying the generating stages. Existence of a positive ordinary asymptotic density is the separate exact-density question. The OMA reductions split the counting problem modulo three and formulate Cauchy criteria for the global density. [Green 63](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/63.lean) · [Canonical Erdős 424 predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/424.lean) · [Korsky's paper](https://arxiv.org/abs/2608.07910) · [Alexeev formalization](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos424.lean#L6400) · [DeepMind proof reference](https://github.com/google-deepmind/formal-conjectures/pull/6076) · [OMA residue split](https://github.com/lefttosolve2/open-math-agents/pull/5391) · [OMA integer criterion](https://github.com/lefttosolve2/open-math-agents/pull/119268)

## From one global count to each local count

Write \(F_a(x)=ax-1\). An induction first excludes \(1\bmod3\) from \(S\). For the converse, work modulo \(6M\). Two generated multipliers \(u,v\) are units there, both are \(5\bmod6\), and \(\gcd(v-u,6M)=6\). The seed construction iterates \(F_2,F_3\); it checks generation with the distinct-input condition at every step. The residue maps \(F_u,F_v\) permute any finite subset that is forward invariant under them. Comparing the two orders of composition gives translation by \(v-u\), hence all translations by multiples of six. On the four allowed residues \(0,2,3,5\bmod6\), \(F_u\) and \(F_2\) connect every ordered pair. Lifting this finite connectivity gives a word in generated multipliers from every admissible input class to a prescribed target class.

For each input residue fix one such word. Above a finite cutoff, the word acts on positive generated integers by an injective affine function, and all intermediate inputs are distinct from their multipliers. Recording the input residue together with the final value gives an injection. In particular if \(C(X)=|S\cap[0,X)|\) and \(C_{M,y}(X)\) counts the target class below \(X\), there exist integers \(K>0,B\ge0\) such that
\[
 C(X)\le B+6M\,C_{M,y}(KX)\qquad(X\ge0).
\]
Monotonicity of the counts fills the gaps between consecutive multiples of \(K\). The global linear lower bound now gives positive lower density in the target class.

## Declarations

* `Erdos424LocalUnitPair.chosen` constructs the generated unit pair for each modulus.
* `Erdos424AdmissibleLifts.inadmissible` and `Erdos424TailInjectionCounts.class_count` prove emptiness and the finite counting inequality, respectively.
* `Erdos424PositiveResidueClasses.profile` takes a global linear counting bound as input. `Erdos424GlobalDensityInput.class_profile` and `attained` discharge that input using the published theorem and classify lower density and residue attainment.

## Replay

The thirteen ordinary modules replay from the pinned Lean 4.33.1 checkout with the notebook runner. Set `runner="$PWD/scripts/replay-research"` at the notebook root and run `(cd "$FC" && lake env python3 "$runner" Erdos424PositiveResidueClasses)`. The final template additionally imports the published proof. The reconstruction below wraps that file in a namespace and qualifies its root alias. It uses the published package's elaboration options. From the notebook root with `FC` pointing to the pinned checkout, run

```sh
set -eu
work=$(mktemp -d)
curl -fsSL https://raw.githubusercontent.com/plby/lean-proofs/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos424.lean -o "$work/original"
test "$(git hash-object "$work/original")" = d391ce8cd572686e1a638dd6b24431d18e673942
python3 - "$work" <<'PY'
from pathlib import Path
import sys
d=Path(sys.argv[1])
s=(d/'original').read_text()
s=s.replace('\nimport Mathlib\n','\nimport Mathlib\n\nnamespace Erdos424PublishedDensity\n')
s=s.replace('_root_.Erdos424.','_root_.Erdos424PublishedDensity.Erdos424.')
(d/'Erdos424PublishedDensity.lean').write_text(s+'\nend Erdos424PublishedDensity\n')
PY
test "$(git hash-object "$work/Erdos424PublishedDensity.lean")" = 029362f7375d999c600f9e494da258d48659164d
modules="Erdos424HofstadterAffineSeeds Erdos424LocalMultiplierPowers Erdos424RamifiedProgressionSteps Erdos424LocalUnitPair Erdos424UnitCommutatorOrbits Erdos424AdmissibleResidueGraph Erdos424ResidueSixQuotient Erdos424CongruenceObstruction Erdos424AffineResidueMaps Erdos424AdmissibleLifts Erdos424TailInjectionCounts Erdos424ClassDensityTransfer Erdos424PositiveResidueClasses Erdos424GlobalDensityInput"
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
    if [ "$n" = Erdos424PublishedDensity ]; then
      lean -Dpp.unicode.fun=true -DrelaxedAutoImplicit=false -Dweak.linter.mathlibStandardSet=true -DmaxSynthPendingDepth=3 --root="$work" -o "$work/$n.olean" "$work/$n.lean"
    else
      lean --root="$work" -o "$work/$n.olean" "$work/$n.lean"
    fi
    RESEARCH_REPLAY_PATH="$LEAN_PATH" RESEARCH_REPLAY_MODULE="$n" \
      env -u LEAN_PATH lean "$work/check.lean"
  done
' _ "$work" Erdos424PublishedDensity $modules)
```

The independent run replayed all 14 new modules and checked 64 named axiom reports against the development objects. The published input separately passed its own fresh kernel replay and 12 named reports. The comparison checked the pinned distinct-input generator, its stages and union, global lower density and the ordinary density limit. All named reports used axioms among `propext`, `Classical.choice` and `Quot.sound`. The host inventory covered 282 sources and 1,410 object components. Published proof replay SHA-256 `b23bf7f0c68777566dc761878ecf16fe69a03b6f3c69ddfddc1ea1364075f2e6`. Notebook replay SHA-256 `a0ac2b7d05038d5485b9d0a33a8562ed72efd815c475bb2262efd53c79c5bffe`.
