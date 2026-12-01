import Mathlib

/-! Explicit approximation of two evaluations of a monic polynomial whose roots are far away. -/
namespace CunninghamChain.JonesUnitEquations
open Polynomial
open scoped Polynomial

theorem root_ratio {x y z : ℂ} {R : ℝ} (R4 : 4 ≤ R) (far : R ≤ ‖z‖)
    (x1 : ‖x‖ ≤ 1) (y1 : ‖y‖ ≤ 1) :
    ‖(x-z)/(y-z)-1‖ ≤ 4/R ∧ ‖(x-z)/(y-z)‖ ≤ 2 := by
  have b:=norm_sub_norm_le z y
  rw [norm_sub_rev z y] at b
  have pos : 0 < ‖y-z‖ := by linarith
  have nz:=norm_pos_iff.mp pos
  have h : (x-z)/(y-z)-1=(x-y)/(y-z) := by field_simp;ring
  have c:=norm_sub_le x y
  have out : ‖(x-z)/(y-z)-1‖ ≤ 4/R := by
    rw [h,norm_div,div_le_div_iff₀ pos (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ R by linarith) (show 0 ≤ 2-‖x-y‖ by linarith)]
  have u := norm_sub_norm_le ((x-z)/(y-z)) 1
  rw [norm_one] at u
  refine ⟨out,?_⟩
  have : 4/R ≤ 1 := (div_le_one (by linarith)).mpr R4
  linarith

theorem product_ratio (s : Multiset ℂ) {x y : ℂ} {R : ℝ} (R4 : 4 ≤ R)
    (x1 : ‖x‖ ≤ 1) (y1 : ‖y‖ ≤ 1) (far : ∀ z∈s,R ≤ ‖z‖) :
    ‖(s.map (x-·)).prod/(s.map (y-·)).prod-1‖ ≤ 4/R*((2:ℝ)^s.card-1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have h:=root_ratio R4 (far z (by simp)) x1 y1
    have old:=ih (fun w hw=>far w (by simp [hw]))
    let a:=(x-z)/(y-z)
    let v:=(s.map (x-·)).prod/(s.map (y-·)).prod
    change ‖a-1‖ ≤ 4/R ∧ ‖a‖ ≤ 2 at h
    change ‖v-1‖ ≤ _ at old
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,mul_div_mul_comm]
    change ‖a*v-1‖ ≤ _
    calc
      ‖a*v-1‖ = ‖a*(v-1)+(a-1)‖ := by congr 1;ring
      _ ≤ ‖a‖*‖v-1‖+‖a-1‖ := by simpa only [norm_mul] using norm_add_le (a*(v-1)) (a-1)
      _ ≤ 2*(4/R*((2:ℝ)^s.card-1))+4/R :=
        add_le_add ((mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left old (by norm_num))) h.1
      _ = _ := by rw [pow_succ];ring

theorem polynomial_ratio {P : ℂ[X]} (mon : P.Monic) {x y : ℂ} {R : ℝ}
    (R4 : 4 ≤ R) (x1 : ‖x‖ ≤ 1) (y1 : ‖y‖ ≤ 1) (far : ∀ z∈P.roots,R ≤ ‖z‖) :
    ‖P.eval x/P.eval y-1‖ ≤ 4/R*((2:ℝ)^P.natDegree-1) := by
  have sp:=IsAlgClosed.splits P
  rw [sp.eval_eq_prod_roots_of_monic mon,sp.eval_eq_prod_roots_of_monic mon,sp.natDegree_eq_card_roots]
  exact product_ratio P.roots R4 x1 y1 far

#print axioms polynomial_ratio
end CunninghamChain.JonesUnitEquations
