import Mathlib

/-! Products of mutual distances for the auxiliary Vandermonde determinant. -/
namespace CunninghamChain.JonesDiscriminant
open Finset Matrix
open scoped BigOperators

noncomputable def separation {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∏ i,∏ j,if i<j then ‖z j-z i‖ else 1

theorem separation_eq_det {n : ℕ} (z : Fin n → ℂ) :
    separation z=‖(vandermonde z).det‖ := by
  classical
  rw [Matrix.det_vandermonde,norm_prod]
  unfold separation
  apply prod_congr rfl
  intro i _
  rw [norm_prod]
  exact (prod_filter (fun j : Fin n => i<j) (fun j => ‖z j-z i‖)).symm.trans
    (by simp [Finset.filter_lt_eq_Ioi])

private theorem pair_split {d k : ℕ} (x : Fin d → ℂ) (y : Fin k → ℂ) :
    separation (Fin.append x y)=separation x*separation y*(∏ i,∏ j,‖y j-x i‖) := by
  classical
  have aa (i j : Fin d) : Fin.castAdd k i < Fin.castAdd k j ↔ i<j := Iff.rfl
  have ab (i : Fin d) (j : Fin k) : Fin.castAdd k i < Fin.natAdd d j := by change i.val<d+j.val;omega
  have ba (i : Fin k) (j : Fin d) : ¬Fin.natAdd d i < Fin.castAdd k j := (ab j i).not_gt
  simp only [separation,Fin.prod_univ_add,Fin.append_left,Fin.append_right,
    aa,Fin.natAdd_lt_natAdd_iff,ab,
    if_true,ba,if_false,prod_const_one,prod_mul_distrib]
  ring

theorem appended_row_bound {d k : ℕ} (x : Fin d → ℂ) (y : Fin k → ℂ)
    {R : Fin d → ℝ} (hR : ∀ i, 1≤R i) (hx : ∀ i,‖x i‖≤R i) (hy : ∀ j,‖y j‖≤1) :
    separation x*separation y*(∏ i,∏ j,‖y j-x i‖) ≤
      ((d+k).factorial:ℝ)*(∏ i,R i)^(d+k) := by
  classical
  rw [←pair_split,separation_eq_det,Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have each (σ : Equiv.Perm (Fin (d+k))) :
      ‖Equiv.Perm.sign σ • ∏ i, (vandermonde (Fin.append x y)) (σ i) i‖ ≤ (∏ i,R i)^(d+k) := by
    rw [norm_units_zsmul,norm_prod]
    simp only [vandermonde_apply,norm_pow]
    have term (i : Fin (d+k)) : ‖Fin.append x y (σ i)‖^i.val ≤
        (Fin.append (fun j : Fin d => R j^(d+k)) (fun _ : Fin k => (1:ℝ)) (σ i)) := by
      generalize σ i = a
      refine Fin.addCases (fun j => ?_) (fun j => ?_) a
      · simp only [Fin.append_left]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hx j) _).trans (pow_le_pow_right₀ (hR j) i.isLt.le)
      · simp only [Fin.append_right]
        exact pow_le_one₀ (norm_nonneg _) (hy j)
    refine (prod_le_prod (fun _ _ => by positivity) (fun i _ => term i)).trans_eq ?_
    rw [Equiv.prod_comp σ,Fin.prod_univ_add]
    simp [Finset.prod_pow]
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin (d+k)),(∏ i,R i)^(d+k) := sum_le_sum fun σ _ => each σ
    _ = _ := by simp [Fintype.card_perm]

theorem appended_bound {d k : ℕ} (x : Fin d → ℂ) (y : Fin k → ℂ)
    {R : ℝ} (hR : 1≤R) (hx : ∀ i,‖x i‖≤R) (hy : ∀ j,‖y j‖≤1) :
    separation x*separation y*(∏ i,∏ j,‖y j-x i‖) ≤
      ((d+k).factorial:ℝ)*R^((d+k)*d) := by
  simpa [←pow_mul,mul_comm d (d+k)] using
    (appended_row_bound x y (R:=fun _ => R) (fun _ => hR) hx hy)

#print axioms appended_row_bound
#print axioms appended_bound
end CunninghamChain.JonesDiscriminant
