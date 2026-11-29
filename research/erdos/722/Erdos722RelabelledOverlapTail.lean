import Erdos722OverlapVarianceBrackets

/-! An ordinary count of the point permutations giving a large relative overlap error. -/
namespace Erdos722.GlobalOverlap
open Finset Equiv
open scoped Classical
noncomputable section

def tailShare {v : ℕ} (D T : Finset (Finset (Fin v))) (r : ℝ) : ℝ :=
  ((univ.filter fun g : Perm (Fin v) => r≤|(common D T g:ℝ)-mean5 v|).card:ℝ)/Fintype.card (Perm (Fin v))

theorem tail_square {v : ℕ} (large : 10≤v) {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign 3 5) (t : T.IsBlockDesign 3 5) {r : ℝ} (nn : 0≤r) :
    tailShare D T r*r^2≤mean5 v*(1+correction v) := by
  let S := univ.filter fun g : Perm (Fin v) => r≤|(common D T g:ℝ)-mean5 v|
  have sum := sum_le_sum (s:=S) (fun g hg => show r^2≤((common D T g:ℝ)-mean5 v)^2 from
    (pow_le_pow_left₀ nn (mem_filter.mp hg).2 2).trans_eq (sq_abs _))
  simp only [sum_const,nsmul_eq_mul] at sum
  have bound := sum.trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _))
  rw [exact_variance_sum large d t] at bound
  have pp : (0:ℝ)<Fintype.card (Perm (Fin v)) := Nat.cast_pos.mpr Fintype.card_pos
  change (S.card:ℝ)/Fintype.card (Perm (Fin v))*r^2≤_
  rw [div_mul_eq_mul_div,div_le_iff₀ pp]
  linarith only [bound]

theorem relative_tail {v : ℕ} (large : 17≤v) {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign 3 5) (t : T.IsBlockDesign 3 5) {ε : ℝ} (ep : 0<ε) :
    tailShare D T (ε*mean5 v)≤30*(1+16/((v:ℝ)-10)^2)/(ε^2*v) := by
  have hv : (17:ℝ)≤v := by exact_mod_cast large
  have vp : (0:ℝ)<v := by linarith
  have low := mean5_lower (x:=v) (by linarith)
  have mp : 0<mean5 v := by linarith
  have sq := tail_square (by omega : 10≤v) d t (mul_pos ep mp).le
  let R := 1+16/((v:ℝ)-10)^2
  have ru : 1+correction v≤R := by dsimp only [R];linarith only [(correction_sandwich hv).2]
  have rn : 0≤R := by dsimp only [R];positivity
  have step : tailShare D T (ε*mean5 v)*(ε^2*mean5 v)≤R := by
    apply le_of_mul_le_mul_right (a:=mean5 v) _ mp
    have cmp := mul_le_mul_of_nonneg_left ru mp.le
    linarith only [sq,cmp]
  have small : (1:ℝ)/(mean5 v)≤30/v := by
    rw [div_le_div_iff₀ mp vp];linarith only [low]
  have fee := mul_le_mul_of_nonneg_left small rn
  have bound := (le_div_iff₀ (mul_pos (sq_pos_of_pos ep) mp)).mpr step
  apply bound.trans
  change R/(ε^2*mean5 v)≤30*R/(ε^2*v)
  rw [div_mul_eq_div_div_swap,div_mul_eq_div_div_swap]
  apply div_le_div_of_nonneg_right _ (sq_nonneg ε)
  calc R/mean5 v=R*(1/mean5 v) := by ring
       _ ≤ R*(30/v) := fee
       _ = _ := by ring

#print axioms tailShare
#print axioms tail_square
#print axioms relative_tail
end
end Erdos722.GlobalOverlap
