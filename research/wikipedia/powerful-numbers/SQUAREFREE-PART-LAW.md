# The squarefree part of a random powerful integer

Choose uniformly from the positive powerful integers $n\le X$. Each has a unique representation $n=a^2b^3$ with $b$ squarefree. Write $P_X$ for the law of $b$, and use the original constants $A=\zeta(3/2)/\zeta(3)$ and $B=\zeta(2/3)/\zeta(2)$. The limiting law assigns mass $b^{-3/2}/A$ to each positive squarefree $b$. [Original counting function](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean) · [Mark and weighted events](PowerfulOriginalFrequencies.lean)

In the convention $d_{\rm TV}(P_X,P)=\sup_E |P_X(E)-P(E)|$, the original zeta constants give
$$d_{\rm TV}(P_X,P)=-\frac BA X^{-1/6}+O(X^{-5/18}),\qquad -B/A>0.$$
The moving event $E_X=\{b:b\le\lceil X^{2/9}\rceil\}$ already attains this leading error with the same remainder for the signed difference $P_X(E_X)-P(E_X)$. The estimate holds for all sufficiently large real $X$. [Rate and limit](PowerfulSharpVariation.lean) · [Unconditional transfer](PowerfulClassicalVariation.lean.in)

For each positive squarefree $b$, the count in its fiber is $\lfloor\sqrt X/b^{3/2}\rfloor$. Before normalization every fiber loses less than one to rounding. Summing over all fibers gives the exact deficit $A\sqrt X-Q(X)$. Bateman and Grosswald evaluate it as $-B X^{1/3}+O(X^{1/6})$. On $b\le K$ the rounding loss is at most $K$. Beyond $K$ the limiting probability is $O(K^{-1/2})$. Balancing $K/\sqrt X$ with $X^{-1/6}K^{-1/2}$ gives the cutoff $X^{2/9}$ and the error $X^{-5/18}$. [Exact event histogram](PowerfulMarkHistogram.lean) · [Finite variation bounds](PowerfulFloorVariation.lean) · [Moving cutoff](PowerfulMovingCutoff.lean)

Erdős–Szekeres and Bateman–Grosswald supply the classical scalar counting estimates. Genbox’s OMA formalization supplies squarefree summability, normalization and a tail bound. Sky (ChironTheCentaur) formalized the Bateman–Grosswald estimate, and senamakel ported that proof to OMA. The final adapter uses both sources. The Erdős–Szekeres input retains the exact source prefix through `end W4Pow`, so each imported terminal declaration has its own name. [Genbox source](https://github.com/lefttosolve2/open-math-agents/blob/f911f82c1f98be7dde01b15cdd6e7c4e1b556293/proofs/PowerfulNumbersDensity.asymptotic_erdos_szekeres.lean) · [Sky’s proof](https://github.com/ChironTheCentaur/rh-lab-powerful-numbers/blob/467faf0ee95603cd28ff806134bd3e0de330747d/PowerfulFC/BatemanGrosswald.lean) · [senamakel’s port](https://github.com/lefttosolve2/open-math-agents/blob/677fc20046b7c7b4dd329e042616c4b063460468/proofs/PowerfulNumbersDensity.asymptotic_bateman_grosswald.lean)

An independent Lean 4.33.1 replay checked 13 modules, 27 embedded axiom reports, 72 named declarations and four reports in the comparison below. All used at most `propext`, `Classical.choice` and `Quot.sound`.

```lean
import PowerfulClassicalVariation

/-! Compare the squarefree mark law with the original powerful count and zeta constants. -/

set_option pp.fullNames true

open PowerfulNumbersDensity PowerfulNumbersDensity.SquarefreeLaw Filter Real Asymptotics
open scoped Topology

example : (type_of% @PowerfulNumbersDensity.asymptotic_bateman_grosswald) =
    ((fun x : ℝ => (Q x:ℝ) - A*x^((1:ℝ)/2) - B*x^((1:ℝ)/3)) =O[atTop]
      fun x : ℝ => x^((1:ℝ)/6)) := rfl

example (x : ℝ) : Q x = {n : ℕ | 0<n ∧ n.Powerful ∧ (n:ℝ) ≤ x}.ncard := rfl

example (n : ℕ) : n.Powerful ↔ ∀ p ∈ n.primeFactors, p^2 ∣ n := Iff.rfl

example (x : ℝ) (E : Set ℕ) : observed x E =
    ({n : ℕ | 0<n ∧ n.Powerful ∧ (n:ℝ) ≤ x ∧
      ∃ b ∈ E, Squarefree b ∧ ∃ a : ℕ, 0<a ∧ a^2*b^3=n}.ncard : ℝ) / Q x := rfl

example (E : Set ℕ) : limiting E = (∑' b : ℕ,
    E.indicator (fun k : ℕ => if Squarefree k then 1/√((k:ℝ)^3) else 0) b) / A := rfl

example (x : ℝ) : variation x =
    sSup (Set.range fun E : Set ℕ => |observed x E - limiting E|) := rfl

example (x : ℝ) (b : ℕ) : b ∈ smallParts x ↔ b ≤ ⌈x^((2:ℝ)/9)⌉₊ := by
  simp [smallParts]

example : Tendsto (fun x : ℝ => x^((1:ℝ)/6)*variation x) atTop (𝓝 (-B/A)) ∧ 0 < -B/A :=
  original_limit

#print axioms PowerfulNumbersDensity.SquarefreeLaw.classical_input
#print axioms PowerfulNumbersDensity.SquarefreeLaw.coefficient_pos
#print axioms PowerfulNumbersDensity.SquarefreeLaw.original
#print axioms PowerfulNumbersDensity.SquarefreeLaw.original_limit
```

Run from the notebook root with the pinned DeepMind checkout at `$FC` and the two OMA commits in `$OMA`. The script verifies both external digests and the exact prefix used for Genbox’s inputs.

```sh
set -e
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
external="$snapshot/external"
mkdir -p "$external"
python3 - "$OMA" "$external" <<'PY'
import hashlib
import pathlib
import subprocess
import sys

oma, out = sys.argv[1], pathlib.Path(sys.argv[2])
def source(ref, expected):
    data = subprocess.check_output(["git", "-C", oma, "show", ref])
    assert hashlib.sha256(data).hexdigest() == expected
    return data

bg = source(
    "677fc20046b7c7b4dd329e042616c4b063460468:proofs/PowerfulNumbersDensity.asymptotic_bateman_grosswald.lean",
    "05846afa164f0a2061df4970cec0cd3455bfe755b577d5ddd419bcfaa896bff7",
)
es = source(
    "f911f82c1f98be7dde01b15cdd6e7c4e1b556293:proofs/PowerfulNumbersDensity.asymptotic_erdos_szekeres.lean",
    "bcc95d420b4721c2dd78079bae7b0de311774243bcde4d7be038c9114410f3aa",
)
marker = b"theorem OMA.solution :"
assert es.count(marker) == 1
prefix = es.partition(marker)[0]
assert hashlib.sha256(prefix).hexdigest() == "8986f0cc2e988449a3648306723208472bec1cfaf93e5f9a08ea8546d6c799c8"
(out / "PowerfulClassicalInput.lean").write_bytes(bg)
(out / "PowerfulSquarefreeInput.lean").write_bytes(prefix)
PY
adapter="$snapshot/research/wikipedia/powerful-numbers/PowerfulClassicalVariation.lean"
cp "$adapter.in" "$adapter"
(cd "$FC" && lake build FormalConjectures.Wikipedia.PowerfulNumbersDensity && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$1:$LEAN_SRC_PATH"
  (cd "$1" && lean -R . -o PowerfulClassicalInput.olean PowerfulClassicalInput.lean &&
    lean -R . -o PowerfulSquarefreeInput.olean PowerfulSquarefreeInput.lean)
  python3 "$2/scripts/replay-research" PowerfulClassicalVariation
' sh "$external" "$snapshot")
```
