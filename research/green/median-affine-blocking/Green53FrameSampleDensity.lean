import Green53CovectorTransport
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! # A uniform lower bound for the proportion of invertible binary matrices -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53MedianAffineBlocking
open scoped Classical
local notation "F" => ZMod 2

theorem frame_product (n : ℕ) : Fintype.card (Frame n)=∏ i∈range n,(2^n-2^i : ℕ) := by
  let e := (Matrix.GeneralLinearGroup.toLin : Matrix.GeneralLinearGroup (Fin n) F ≃* _).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F (Cube n))
  rw [←Nat.card_eq_fintype_card,←Nat.card_congr e.toEquiv,Matrix.card_GL_field]
  simp only [ZMod.card]
  exact Fin.prod_univ_eq_prod_range (fun i => 2^n-2^i) n

theorem product_floor {I : Type*} [DecidableEq I] (s : Finset I) (w : I→ℝ)
    (low : ∀ i∈s,0≤w i) (high : ∀ i∈s,w i≤1) :
    1-∑ i∈s,w i ≤ ∏ i∈s,(1-w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have small := ih (fun j hj => low j (mem_insert_of_mem hj)) (fun j hj => high j (mem_insert_of_mem hj))
    have pos := sub_nonneg.mpr (high i (mem_insert_self ..))
    have paired := mul_le_mul_of_nonneg_left small pos
    have bonus := mul_nonneg (low i (mem_insert_self ..)) (sum_nonneg (s:=s) (f:=w) (fun j hj => low j (mem_insert_of_mem hj)))
    rw [sum_insert hi,prod_insert hi]
    nlinarith

theorem frame_sample_floor (n : ℕ) : ((2:ℝ)^n)^n ≤ 4*(Fintype.card (Frame n):ℝ) := by
  cases n with
  | zero => simp [frame_product]
  | succ n =>
    let A : ℝ := 2^(n+1)
    have pos : 0<A := by unfold A; positivity
    have geom (m : ℕ) : (∑ i∈range m,(2:ℝ)^i)=2^m-1 := by
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ,ih,pow_succ]; ring
    have prod := product_floor (range n) (fun i => (2:ℝ)^i/A)
      (fun i _ => by positivity) (fun i hi => (div_le_one pos).mpr (pow_le_pow_right₀ (by norm_num) (by simpa [A] using (mem_range.mp hi).le.trans (Nat.le_succ n))))
    have half : (1:ℝ)/2 ≤ ∏ i∈range n,(1-2^i/A) := by
      apply le_trans _ prod
      rw [←sum_div,geom]
      have eqn : A=2^n*2 := by simp [A,pow_succ]
      have h : ((2:ℝ)^n-1)/A ≤ 1/2 := (div_le_iff₀ pos).mpr (by rw [eqn]; linarith)
      linarith
    have last : 1-(2:ℝ)^n/A=1/2 := by
      have non : (2:ℝ)^n≠0 := by positivity
      dsimp [A]; rw [pow_succ]; field_simp [non]; ring
    have vol : (Fintype.card (Frame (n+1)):ℝ)=∏ i∈range (n+1),(A-2^i) := by
      rw [frame_product,Nat.cast_prod]
      apply prod_congr rfl
      intro i hi
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide) (mem_range.mp hi).le)]
      push_cast
      rfl
    have norm : ∀ i,1-(2:ℝ)^i/A=(A-2^i)/A := fun i => by field_simp
    have full : (1:ℝ)/4 ≤ ∏ i∈range (n+1),(1-2^i/A) := by
      rw [prod_range_succ,last]
      linarith
    simp only [norm,prod_div_distrib,prod_const,card_range,←vol] at full
    have scale := (le_div_iff₀ (pow_pos pos _)).mp full
    change A^(n+1)≤_
    linarith

end Green53MedianAffineBlocking

#print axioms Green53MedianAffineBlocking.frame_product
#print axioms Green53MedianAffineBlocking.product_floor
#print axioms Green53MedianAffineBlocking.frame_sample_floor
