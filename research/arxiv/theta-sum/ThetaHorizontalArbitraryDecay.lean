import ThetaHorizontalMomentCost
import ThetaHorizontalPrimeObstruction

/-! Every power saving for the actual shell required by a small prime theta sum. -/
namespace Arxiv.«2501.03234».ThetaHorizontalArbitraryDecay
open Finset Filter Real ThetaHorizontalShellSignal ThetaHorizontalShellDecay ThetaHorizontalCommonPeriod
open ThetaHorizontalMomentCost ThetaHorizontalBlockMoment ThetaHorizontalWitness ThetaReciprocalResonance
noncomputable section

theorem divisor_power {r : ℕ} (hr : 0<r) : ∃ B : ℝ,0<B ∧ ∀ n : ℕ,0<n →
    (divisorMax (n^r):ℝ)^(2*r)≤B*n := by
  let δ := 1/((r:ℝ)*(2*r))
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have hδ : 0<δ := by unfold δ;positivity
  obtain ⟨C,hC,H⟩ := divisor_max_le hδ
  refine ⟨C^(2*r),by positivity,?_⟩
  intro n hn
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (H (n^r) (pow_pos hn _)) (2*r)
  rw [mul_pow,Nat.cast_pow] at h
  apply h.trans_eq
  congr 1
  rw [←Real.rpow_natCast (n:ℝ) r,←Real.rpow_mul hp.le,
    ←Real.rpow_natCast,←Real.rpow_mul hp.le]
  have hx : (r:ℝ)*δ*((2*r:ℕ):ℝ)=1 := by push_cast;dsimp [δ];field_simp
  rw [hx,rpow_one]

theorem any_power (A : ℕ) : ∀ᶠ k : ℕ in atTop,fraction k≤1/((2:ℝ)^k)^A := by
  let r := A+3
  have hr : 0<r := by dsimp [r];omega
  obtain ⟨B,hB,hd⟩ := divisor_power hr
  let c := 2*cost r*exp 5*B*((2:ℝ)^50)^(2*r+4)
  have hc₀ : 0≤cost r := by unfold cost;positivity
  have hc : 0<c := by dsimp [c,cost];positivity
  filter_upwards [fit,eventually_ge_atTop 1,absorb hc (by norm_num : (0:ℝ)<1) (4+2*(2*r+4))]
    with k hfit hk hpoly
  rw [rpow_one] at hpoly
  let X := (2:ℝ)^k
  have hX : 0<X := by dsimp [X];positivity
  have H := ThetaHorizontalMomentCost.finite (X:=2^k) (M:=budget k) r (by unfold budget;positivity) hfit
  have hu := unit_cost hk
  rw [pow_succ,mul_comm (2^k) 2] at hu
  have hv := hd (2*2^k) (by positivity)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hv
  have hm : (budget k:ℝ)=2^50*((k:ℝ)+1)^2 := by norm_num [budget]
  change fraction k*((2^k:ℕ):ℝ)^r≤_ at H
  simp only [Nat.cast_pow,Nat.cast_ofNat] at H
  have hf : fraction k*X^r≤cost r*(exp 5*((k:ℝ)+1)^4)*(B*(2*X))*
      (2^50*((k:ℝ)+1)^2)^(2*r+4)*X := by
    rw [←hm]
    apply H.trans
    rw [mul_div_assoc]
    gcongr
  have hh : fraction k*X^r≤(c*((k:ℝ)+1)^(4+2*(2*r+4)))*X^2 := by
    apply hf.trans_eq
    dsimp [c]
    simp only [pow_add,pow_mul,mul_pow]
    ring
  have htt := hh.trans (mul_le_mul_of_nonneg_right hpoly (sq_nonneg X))
  change fraction k*X^r≤X*X^2 at htt
  apply (le_div_iff₀ (pow_pos hX A)).mpr
  apply le_of_mul_le_mul_right (a:=X^3) _ (by positivity)
  dsimp only [r] at htt
  rw [pow_add] at htt
  change fraction k*X^A*X^3≤1*X^3
  nlinarith only [htt]

theorem prime {A k₀ : ℕ} : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
    (S p:ℝ)≤(p:ℝ)*log p/100 → ∃ k≥k₀,∃ N∈Icc (2^k) (2*2^k),
      window p N (1/8) ∧ horizontalSignal p N ∧ 2*2^k<p ∧ fraction k≤1/((2:ℝ)^k)^A ∧
      ∃ u∈classes k,(u:ZMod (period (2*2^k)))=(p:ZMod (period (2*2^k))) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (any_power A)
  filter_upwards [ThetaHorizontalPrimeObstruction.prime_obstruction (by norm_num : (0:ℝ)<1) (max K k₀)]
    with p hp
  intro hP ho hsmall
  obtain ⟨k,hk,N,hN,hw,hs,hr,_,hu⟩ := hp hP ho hsmall
  exact ⟨k,(le_max_right ..).trans hk,N,hN,hw,hs,hr,hK k ((le_max_left ..).trans hk),hu⟩

#print axioms any_power
#print axioms prime
end
end Arxiv.«2501.03234».ThetaHorizontalArbitraryDecay
