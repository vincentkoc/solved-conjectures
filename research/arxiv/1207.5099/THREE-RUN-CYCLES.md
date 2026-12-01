# Three-run cycles of length at most 18

Guy, Khovanova and Salazar ask whether their 10- and 11-cycles are the only three-run cycles below a larger length. They credit Bremner’s three-run casework through length 10. Their Section 9 question has an affirmative answer through **length 18**, with no bound on either starting term. [Original paper, Theorem 18 and Section 9](https://arxiv.org/pdf/1207.5099v2#page=17)

Take positive integers `x,y` and a positive return length `L ≤ 18` for the original subprime step. Exclude a fixed starting pair. Exactly three of the `L` second coordinates are even if and only if one of the following holds.

- `L = 10` and the starting pair is a rotation of `(127,509)`.
- `L = 11` and the starting pair is a rotation of `(37,199)`.

The forward implication allows any positive return length, including a nonminimal one. The fixed pair `(2,2)` has three even positions over a return of length 3, which explains the nonfixed hypothesis. The reverse implication verifies both starting pairs, their exact periods and all rotations. Any further three-run cycle has length at least 19. The known 18-cycle has four runs. Eventual periodicity of every positive orbit remains open. [Original parity pattern](https://arxiv.org/pdf/1207.5099v2#page=3) · [Pinned step and conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1207.5099/SubprimeFibonacci.lean)

## Proof

Three even places split a positive nonfixed return into three of the authors’ runs, including the run crossing the end of the return. Each has at least three terms. Up to cyclic rotation there are 76 ordered run-length triples with total length from 9 through 18.

For each triple, six node divisors and the intervening divisions by two determine a product of two-by-two matrices. A return gives eigenvalue one and hence an integer equation for the six divisors. In its reciprocal form the nonconstant terms have nonnegative coefficients. Replacing an unused reciprocal by zero strictly lowers the sum at a solution. Substituting one trial divisor into every free position gives a certified upper bound for the least remaining divisor. Branching on that least divisor, with ties settled by position, covers every admissible tuple. With two free positions the cleared equation is bilinear. Fixing one value determines the other by a single integer division with a checked remainder.

A return on coprime coordinates determines the primitive starting pair from a matrix row. The certificate checks the original divisors. In the larger configurations it can reject a proposed chronological word as soon as a proposed division is inexact, a divisor is too large, or a smaller factor contradicts the least-prime-factor rule. The only trial factors this screen needs are 2, 3, 5, 7, 11, 13 and 17. Its soundness follows from the original step for every positive starting pair.

| Return length | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Cyclic run configurations | 1 | 1 | 2 | 4 | 5 | 7 | 10 | 12 | 15 | 19 |

Xianghe Li treated **two** runs through length 80, extending Bremner’s length-30 result. The notebook’s separate two-run proof covers all lengths. Its fixed-return-height theorem gives a finite height search for arbitrary run counts. The three-run classification above uses the individual run patterns and checks their possible returns. [Li’s preprint](https://doi.org/10.5281/zenodo.22330525) · [Two-run proof](https://github.com/vincentkoc/solved-conjectures/pull/1297) · [Fixed-return-height result](https://github.com/vincentkoc/solved-conjectures/pull/1331)

The Open Math Agents entry for OEIS A282814 asks whether seven named period lengths exhaust all positive orbits. A separate submission bounds orbit prefixes in terms of prime and odd-composite steps. The finite classification here assumes a return and counts exactly three even terms. [OEIS formulation](https://github.com/lefttosolve2/open-math-agents/pull/88316) · [Prefix reduction](https://github.com/lefttosolve2/open-math-agents/pull/130301)

## Lean verification

The original-coordinate statement is `Arxiv.«1207.5099».ThreeRun.original_three_run`. The theorem `Arxiv.«1207.5099».ThreeRun.given_cycles` checks the least periods and all rotations. [Original-coordinate theorem](SubprimeThreeRunOriginalClassification.lean) · [Cycle witnesses](SubprimeThreeRunKnownCycles.lean)

From the notebook, set `runner="$PWD/scripts/replay-research"`. In the Lake environment of the pinned formal-conjectures tree, run `lake env python3 "$runner" SubprimeThreeRunOriginalClassification`. The canonical source pin is `f606af160664c5a10952e9a957b100a1cd45bbeb`, with Lean 4.33.1.

An independent build reproduced all 47 new module objects byte-for-byte and replayed each in the Lean kernel. The 34 imported notebook modules and the pinned upstream definition came from separately replayed, source-matched builds. The new sources contain 108 explicit axiom reports. The joined audit checked 1,452 compiler-owned named declarations, including 587 private declarations. Their dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`. All eight reports in the comparison below matched between development and independent builds.

The following comparisons use the original positive-pair recurrence, the exact count of even terms, and the upstream eventual-periodicity predicate.

```lean
import SubprimeThreeRunOriginalClassification

/-! Compare the published three-run question with the author's run convention and the pinned step. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099»

#guard_msgs (drop info) in
#check (@Arxiv.«1207.5099».conjecture :
  ∀ x y : ℕ, 0 < x → 0 < y → EventuallyPeriodic (x,y))

example (x y : ℕ) : step (x,y) = (y,subprimePart (x+y)) := rfl

example (P : ℕ × ℕ) : EventuallyPeriodic P ↔
    ∃ n L : ℕ, 0 < L ∧ (step^[L]) ((step^[n]) P) = (step^[n]) P := Iff.rfl

example (P : ℕ × ℕ) (L : ℕ) : TwoRun.evenPlaces P L =
    (Finset.range L).filter (fun j => Even (((step^[j]) P).2)) := rfl

example (x y L : ℕ) (hx : 0 < x) (hy : 0 < y) (hp : 0 < L) (hL : L ≤ 18)
    (ret : (step^[L]) (x,y) = (x,y)) (nf : step (x,y) ≠ (x,y)) :
    ((Finset.range L).filter (fun j => Even (((step^[j]) (x,y)).2))).card = 3 ↔
      (L=10 ∧ ∃ j < 10, (step^[j]) (127,509) = (x,y)) ∨
      (L=11 ∧ ∃ j < 11, (step^[j]) (37,199) = (x,y)) :=
  ThreeRun.original_three_run x y L hx hy hp hL ret nf

example {L : ℕ} {P : ℕ × ℕ} (h : ThreeRun.known L P = true) :
    TwoRun.PositiveState P ∧ ¬Function.IsFixedPt step P ∧ Function.IsPeriodicPt step L P ∧
    (TwoRun.evenPlaces P L).card = 3 ∧ ∀ j, 0 < j → j < L → ¬Function.IsPeriodicPt step j P :=
  ThreeRun.given_cycles h

#print axioms Arxiv.«1207.5099».ThreeRun.three_cuts
#print axioms Arxiv.«1207.5099».ThreeRun.score_identity
#print axioms Arxiv.«1207.5099».ThreeRun.verify_sound
#print axioms Arxiv.«1207.5099».ThreeRun.pairs_sound
#print axioms Arxiv.«1207.5099».ThreeRun.screened_sound
#print axioms Arxiv.«1207.5099».ThreeRun.terminal_sound
#print axioms Arxiv.«1207.5099».ThreeRun.given_cycles
#print axioms Arxiv.«1207.5099».ThreeRun.original_three_run

end Arxiv.«1207.5099»
```
