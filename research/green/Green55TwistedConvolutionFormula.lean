import Green55SplitPhaseCharacters

/-! # Partial Fourier formula for the split bilinear test -/

open Finset Green55SplitPhaseCharacters
open scoped ComplexConjugate

namespace Green55TwistedConvolutionFormula

variable {p m : ℕ} [NeZero p]

/-- Numerator of the three-factor correlation after the diagonal change of variables. -/
noncomputable def twisted (A B C : V p m → V p m → ℂ) : ℂ :=
  ∑ w, ∑ v, ∑ t, ∑ h, A (v+w) (t+h) * B v t * C w h * character t w

theorem slice (a b c : V p m → ℂ) (w : V p m) :
    ∑ q, transform a q * transform b (w-q) * transform c (-q) =
      (Fintype.card (V p m) : ℂ) * ∑ t, ∑ h, a (t+h) * b t * c h * character t w := by
  let term (q t h : V p m) := (b t*c h*character t w) *
    (transform a q * conj (character (t+h) q))
  have point (q : V p m) : transform a q * transform b (w-q) * transform c (-q) =
      ∑ t, ∑ h, term q t h := by
    have ab : transform a q * transform b (w-q) =
        ∑ t, transform a q * (b t * character t (w-q)) := Finset.mul_sum _ _ _
    rw [ab,Finset.sum_mul]
    apply sum_congr rfl
    intro t _
    rw [show transform c (-q) = ∑ h, c h * character h (-q) from rfl,Finset.mul_sum]
    apply sum_congr rfl
    intro h _
    simp only [term,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,add_left,map_mul]
    ring
  simp_rw [point]
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro h _
  simp only [term,← Finset.mul_sum,inversion]
  ring

theorem triangle_formula (A B C : V p m → V p m → ℂ) :
    ∑ i, ∑ j, transform (C (i-j)) (-i) * ∑ k, transform (A (i-k)) i * transform (B (j-k)) (-j) =
      (Fintype.card (V p m) : ℂ) * twisted A B C := by
  classical
  let F (i w v : V p m) := transform (A (v+w)) i * transform (B v) (w-i) * transform (C w) (-i)
  have hj (i j : V p m) :
      transform (C (i-j)) (-i) * ∑ k, transform (A (i-k)) i * transform (B (j-k)) (-j) =
        ∑ v, F i (i-j) v := by
    rw [Finset.mul_sum,← (Equiv.subLeft j).sum_comp (fun v => F i (i-j) v)]
    apply sum_congr rfl
    intro k _
    simp only [F,Equiv.subLeft_apply,show (j-k)+(i-j)=i-k by abel,
      show (i-j)-i = -j by abel]
    ring
  simp_rw [hj]
  have hw (i : V p m) : (∑ j, ∑ v, F i (i-j) v) = ∑ w, ∑ v, F i w v :=
    (Equiv.subLeft i).sum_comp (fun w => ∑ v, F i w v)
  simp_rw [hw]
  rw [sum_comm,twisted,Finset.mul_sum]
  apply sum_congr rfl
  intro w _
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  exact slice (A (v+w)) (B v) (C w) w

end Green55TwistedConvolutionFormula

#print axioms Green55TwistedConvolutionFormula.slice
#print axioms Green55TwistedConvolutionFormula.triangle_formula
