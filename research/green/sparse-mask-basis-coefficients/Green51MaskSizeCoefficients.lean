import Green51SparseMaskSeedTransport

/-! # Uniform asymptotic root-size coefficients for sparse forbidden sets -/

open scoped Pointwise

open Finset Filter Green33BinaryDirections Green33PowerBasisMinimum
open scoped Classical Pointwise Topology

namespace Green51MaskLift

noncomputable def rootSize {n : ℕ} (D : Finset (Cube n)) : ℕ :=
  sInf {r | ∃ W : Finset (Cube n),W+W=Dᶜ ∧ W.card=r}

theorem attained {n : ℕ} {D W : Finset (Cube n)} (eq : W+W=Dᶜ) :
    (∃ B : Finset (Cube n),B+B=Dᶜ ∧ B.card=rootSize D) ∧ rootSize D ≤ W.card := by
  exact ⟨Nat.sInf_mem (s := {r | ∃ B : Finset (Cube n),B+B=Dᶜ ∧ B.card=r}) ⟨_,W,eq,rfl⟩,
    Nat.sInf_le ⟨W,eq,rfl⟩⟩

private theorem small_ratio (j : ℕ) {ε δ : ℝ} (pos : 0 < ε) (tol : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,∀ d : ℕ,(d : ℝ) ≤ ((2 : ℝ)^(2*n+j))^(1/4-ε) →
      ((d : ℝ)+1)/(2 : ℝ)^n < δ := by
  obtain ⟨a,ha⟩ := exists_nat_gt (4/δ)
  let R := a+2
  have hr : 2 ≤ R := by dsimp [R];omega
  have rbig : 4 < (R : ℝ)*δ := by
    have h := (div_lt_iff₀ tol).mp ha
    dsimp [R];push_cast;nlinarith
  obtain ⟨k,kp,ev⟩ := scale_budget j R hr pos
  filter_upwards [ev,eventually_ge_atTop R] with n facts large
  intro d bd
  obtain ⟨_,_,_,mass⟩ := facts d (by rwa [Nat.add_comm])
  have fac : R ≤ R^3*(6*k*2^((n+2)/2)) := by
    have f : 0 < 6*k*2^((n+2)/2) := by positivity
    have rp : 0 < R := by omega
    have h : R ≤ R^3 := by
      rw [pow_succ,pow_two]
      calc R ≤ R*R := Nat.le_mul_of_pos_right _ rp
           _ ≤ _ := Nat.le_mul_of_pos_right _ rp
    exact h.trans (Nat.le_mul_of_pos_right _ f)
  have dcap : d*R ≤ 2^n := (Nat.mul_le_mul_left d fac).trans (by rwa [Nat.mul_assoc] at mass)
  have dd : (d : ℝ)*(R : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast dcap
  have rr : (R : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast large.trans (Nat.lt_two_pow_self (n := n)).le
  have scale : 0 < (2 : ℝ)^n := by positivity
  apply (div_lt_iff₀ scale).mpr
  have both : ((d : ℝ)+1)*R ≤ 2*(2 : ℝ)^n := by linarith
  have strict : 2*(2 : ℝ)^n < δ*(2 : ℝ)^n*R := by
    nlinarith [mul_pos (show 0 < (R:ℝ)*δ-2 by linarith) scale]
  exact lt_of_mul_lt_mul_right (both.trans_lt strict) (by positivity : 0 ≤ (R:ℝ))

private theorem constant_ratio (C : ℝ) :
    Tendsto (fun n : ℕ => C/(2 : ℝ)^n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem parity_coefficient (j : ℕ) {c ε : ℝ} (pos : 0 < ε)
    (baseline : Tendsto (fun n : ℕ => (minimum (Cube (2*n+j)) false 1 : ℝ)/(2 : ℝ)^n)
      atTop (𝓝 c)) (δ : ℝ) (tol : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,∀ D : Finset (Cube (2*n+j)),0 ∉ D →
      (D.card : ℝ) ≤ ((2 : ℝ)^(2*n+j))^(1/4-ε) →
      (∃ W : Finset (Cube (2*n+j)),W+W=Dᶜ ∧ W.card=rootSize D) ∧
        |(rootSize D : ℝ)/(2 : ℝ)^n-c| < δ := by
  have augmented := baseline.add (constant_ratio 3)
  rw [add_zero] at augmented
  obtain ⟨b,up⟩ := (augmented.eventually_lt_const (show c<c+δ by linarith)).exists
  obtain ⟨B,full,szB⟩ := exists_minimum (H := Cube (2*b+j)) false
    (show 1 ≤ Fintype.card (Cube (2*b+j)) from Fintype.card_pos)
  have upper : ((B.card : ℝ)+3)/(2 : ℝ)^b < c+δ := by
    rw [szB,add_div]
    exact up
  obtain ⟨M,mstep⟩ := Filter.eventually_atTop.mp (transport_seed B ((sum_univ_iff B).mpr full) pos)
  have half : 0 < δ/2 := by positivity
  filter_upwards [eventually_ge_atTop (b+M),baseline.eventually_const_lt (show c-δ/2<c by linarith),
    small_ratio j pos half] with n large lower negligible
  intro D zero bd
  let m := n-b
  have bm : b+m=n := by dsimp [m];omega
  have dim : 2*b+j+2*m=2*n+j := by omega
  have get : ∀ T : Finset (Cube (2*n+j)),0 ∉ T →
      (T.card : ℝ) ≤ ((2 : ℝ)^(2*n+j))^(1/4-ε) →
      ∃ V : Finset (Cube (2*n+j)),V+V=Tᶜ ∧ V.card ≤ (B.card+3)*2^m := by
    have h := mstep m (show M ≤ m by dsimp [m];omega)
    rwa [dim] at h
  obtain ⟨V,veq,vc⟩ := get D zero bd
  obtain ⟨witness,cost⟩ := attained veq
  refine ⟨witness,abs_lt.mpr ⟨?_,?_⟩⟩
  · obtain ⟨W,eq,sz⟩ := witness
    have bound := minimum_lower D W eq
    rw [sz] at bound
    have lo : (minimum (Cube (2*n+j)) false 1 : ℝ) ≤ (rootSize D : ℝ)+D.card+1 := by exact_mod_cast bound
    have h := div_le_div_of_nonneg_right lo (show 0 ≤ (2 : ℝ)^n by positivity)
    have small := negligible D.card bd
    rw [add_div,add_div] at h
    rw [add_div] at small
    change c-δ/2 < (minimum (Cube (2*n+j)) false 1 : ℝ)/(2 : ℝ)^n at lower
    linarith
  · have bd' : (rootSize D : ℝ) ≤ ((B.card : ℝ)+3)*(2 : ℝ)^m := by exact_mod_cast cost.trans vc
    have poweq : (2 : ℝ)^n=(2 : ℝ)^b*2^m := by rw [←pow_add,bm]
    have goal : (rootSize D : ℝ)/(2 : ℝ)^n ≤ ((B.card : ℝ)+3)/(2 : ℝ)^b := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),poweq]
      nlinarith [mul_le_mul_of_nonneg_right bd' (show 0 ≤ (2 : ℝ)^b by positivity)]
    linarith

end Green51MaskLift

#print axioms Green51MaskLift.attained
#print axioms Green51MaskLift.parity_coefficient
