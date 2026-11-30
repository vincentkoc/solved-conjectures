import Green39GapBoxComparison
import Green39UniformSpacingApproximation

/-! # The explicit joint law for separated obstruction keys -/

open Finset Real Green39HoleGapMarginal Green39GapBoxComparison Green39SignedGapTests
open Green39UniformSpacingApproximation
open scoped Classical

namespace Green39SeparatedGapProbability

variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq ι]

theorem finite_error (e : J ⊕ J ↪ ι) (n m t : ℕ) (pos : 0 < Fintype.card ι)
    (inside : t < m) (room : Fintype.card J*(m+t) < n) :
    let K := Fintype.card ι-1
    let N := Fintype.card ι+n-1
    let r := exp (-(K:ℝ)/N)
    let a := Fintype.card J*(m-1)
    let b := Fintype.card J*(m+t)
    let prob := ((((univ : Finset ι).finsuppAntidiag n).filter (fun f =>
      ∀ i, obstruction m t (f (e (.inl i))) (f (e (.inr i))))).card:ℝ) /
        (tail (Fintype.card ι) n 0:ℝ)
    |prob-(r^m+r^(m-1)-r^(m+t))^(Fintype.card J)| ≤
      3^(Fintype.card J)*(r^a*penalty N K b) := by
  intro K N r a b prob
  have budget (β : J → Fin 3) : (∑ u, thresholds m t β u) ≤ n := (envelope inside β).2.trans room.le
  have pw (v : ℕ) : r^v=exp (-((v:ℝ)*K/N)) := by
    dsimp [r]
    rw [← exp_nat_mul]
    congr 1
    ring
  have prox (v : ℕ) (av : a ≤ v) (vb : v ≤ b) :
      |(tail (Fintype.card ι) n v:ℝ)/(tail (Fintype.card ι) n 0:ℝ)-r^v| ≤ r^a*penalty N K b := by
    rw [pw, pw]
    exact for_tail pos av vb room
  dsimp only [prob]
  rw [probability e n m t budget]
  exact error J inside _ r _ prox

#print axioms finite_error

end Green39SeparatedGapProbability
