import Green51CubicFixedMatrixLaw

/-! # averaging the exact shear laws over the leading coefficients -/

open scoped Pointwise

open Finset Green51FibreBalance Green51EvenRelationCovers Green51PowerSubspaceCovers
open scoped Classical

namespace Green51CubicMatrixProfile

variable {I K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I]

theorem shear_unit (u z : I → K) (e : ℕ) : 0 ≤ shearRate u z e ∧ shearRate u z e ≤ 1 := by
  unfold shearRate
  constructor
  · positivity
  · rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
    exact_mod_cast card_le_univ _

theorem sample_mean (z : I → K) (e : ℕ) :
    coverProbability z e*Fintype.card (I → Kˣ)=
      ∑ a : I → Kˣ,shearRate (fun i => (a i:K)) z e := by
  let split := Equiv.arrowProdEquivProdArrow I (fun _ => Kˣ) (fun _ => K)
  have total : Fintype.card (I → Kˣ×K)=Fintype.card (I → Kˣ)*Fintype.card (I → K) :=
    (Fintype.card_congr split).trans (Fintype.card_prod _ _)
  have counts : (allCovers z e).card=∑ a : I → Kˣ,
      (univ.filter (fun b : I → K => Covers (fun i => (a i:K)) b z e)).card := by
    let g (w : I → Kˣ×K) : ℕ := if Covers (fun i => ((w i).1:K)) (fun i => (w i).2) z e then 1 else 0
    rw [allCovers,card_filter]
    change (∑ w,g w)=_
    rw [←split.symm.sum_comp g,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [card_filter]
    rfl
  unfold coverProbability shearRate
  rw [counts,total,Nat.cast_mul,Nat.cast_sum,←Finset.sum_div]
  have pos : (Fintype.card (I → Kˣ):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem mean_error {A : Type*} [Fintype A] [Nonempty A] (S : Finset A) (p : A → ℝ) (x P : ℝ)
    (unit : ∀ a,0 ≤ p a ∧ p a ≤ 1) (ok : 0 ≤ x ∧ x ≤ 1)
    (eq : ∀ a∉S,p a=x) (avg : P*Fintype.card A=∑ a,p a) :
    |P-x| ≤ (S.card:ℝ)/Fintype.card A := by
  have ap : (0:ℝ)<Fintype.card A := by exact_mod_cast Fintype.card_pos
  have diff : (P-x)*Fintype.card A=∑ a,(p a-x) := by
    rw [sub_mul,avg,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_comm x]
  have bound (a : A) : |p a-x| ≤ if a∈S then 1 else 0 := by
    by_cases h : a∈S
    · rw [if_pos h,abs_le]
      obtain ⟨lo,hi⟩ := unit a
      constructor <;> linarith only [lo,hi,ok.1,ok.2]
    · simp [h,eq a h]
  rw [le_div_iff₀ ap,←abs_of_pos ap,←abs_mul,diff]
  calc _ ≤ ∑ a,|p a-x| := abs_sum_le_sum_abs ..
       _ ≤ ∑ a : A,if a∈S then (1:ℝ) else 0 := sum_le_sum fun a _ => bound a
       _ = _ := by simp

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.shear_unit
#print axioms Green51CubicMatrixProfile.sample_mean
#print axioms Green51CubicMatrixProfile.mean_error
