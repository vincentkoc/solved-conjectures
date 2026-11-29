import CunninghamSeriesExceptionalBand

/-! A Chebyshev-scale upper count for any subfamily in (k,k²] controls its
reciprocal mass there, uniformly in the family. -/
namespace CunninghamChain.SeriesDeficit
open Finset Real

private theorem dyadic_mass {k : ℕ} (hk : 2≤k) (Q : Finset ℕ)
    (above : ∀ p∈Q,k<p) {ε : ℝ} (cnt : ∀ x≥k,((Q.filter (·≤x)).card:ℝ)*log k≤ε*x)
    (j : ℕ) :
    (∑ p∈Q.filter (·≤2^j*k),(p:ℝ)⁻¹)*log k ≤ 2*ε*j := by
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have lp := Real.log_pos (by exact_mod_cast (show 1<k by omega) : (1:ℝ)<k)
  induction j with
  | zero =>
    have empty : Q.filter (·≤k)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact (above p (mem_filter.mp hp).1).not_ge (mem_filter.mp hp).2
    simp [empty]
  | succ j ih =>
    let a := 2^j*k
    let A := Q.filter (·≤a)
    let B := Q.filter (·≤2*a)
    have ap : 0<a := Nat.mul_pos (pow_pos (by decide) _) (by omega)
    have ka : k≤a := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
    have ab : A⊆B := fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,by
      have := (mem_filter.mp hp).2;change p≤a at this;omega⟩
    have point (p : ℕ) (hp : p∈B \ A) : (p:ℝ)⁻¹≤(a:ℝ)⁻¹ := by
      have pb := (mem_filter.mp (mem_sdiff.mp hp).1).1
      have lo : a<p := lt_of_not_ge fun le => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨pb,le⟩)
      exact inv_anti₀ (by exact_mod_cast ap) (by exact_mod_cast lo.le)
    have bound := sum_le_sum point
    rw [sum_const,nsmul_eq_mul] at bound
    have card : (((B \ A).card:ℕ):ℝ)≤B.card := by exact_mod_cast card_le_card (sdiff_subset : B \ A⊆B)
    have total := bound.trans (mul_le_mul_of_nonneg_right card (by positivity))
    have count := cnt (2*a) (by omega)
    change (B.card:ℝ)*log k≤ε*(↑(2*a):ℝ) at count
    push_cast at count
    have ar : 0<(a:ℝ) := by exact_mod_cast ap
    have step : (∑ p∈B \ A,(p:ℝ)⁻¹)*log k≤2*ε := by
      apply (mul_le_mul_of_nonneg_right total lp.le).trans
      rw [show (B.card:ℝ)*(a:ℝ)⁻¹*log k=(B.card*log k)/a by ring,div_le_iff₀ ar]
      linarith
    rw [show 2^(j+1)*k=2*a by dsimp [a];ring]
    change (∑ p∈B,(p:ℝ)⁻¹)*log k≤_
    rw [←sum_sdiff ab,add_mul,Nat.cast_succ]
    change (∑ p∈A,(p:ℝ)⁻¹)*log k≤_ at ih
    linarith

theorem square_window_mass {k : ℕ} (hk : 2≤k) (Q : Finset ℕ)
    (band : ∀ p∈Q,k<p ∧ p≤k^2) {ε : ℝ} (pos : 0≤ε)
    (cnt : ∀ x≥k,((Q.filter (·≤x)).card:ℝ)*log k≤ε*x) :
    (∑ p∈Q,(p:ℝ)⁻¹) ≤ 4*ε/log 2 := by
  let j := Nat.log 2 k
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have lp := Real.log_pos (by exact_mod_cast (show 1<k by omega) : (1:ℝ)<k)
  have l2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have small : 2^j≤k := Nat.pow_log_le_self _ (by omega)
  have big : k<2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have cap : Q.filter (·≤2^(j+1)*k)=Q := filter_eq_self.mpr (fun p hp =>
    (band p hp).2.trans (by rw [pow_two];exact Nat.mul_le_mul_right _ big.le))
  have b := dyadic_mass hk Q (fun p hp => (band p hp).1) cnt (j+1)
  rw [cap,Nat.cast_succ] at b
  have jl := Real.log_le_log (by positivity : 0<(2:ℝ)^j) (by exact_mod_cast small : (2:ℝ)^j≤k)
  rw [Real.log_pow] at jl
  have l2k := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hk : (2:ℝ)≤k)
  apply (le_div_iff₀ l2).mpr
  apply (le_of_mul_le_mul_right (a:=log k) _ lp)
  have aux := mul_le_mul_of_nonneg_right b l2.le
  have cap' := mul_le_mul_of_nonneg_left (show ((j:ℝ)+1)*log 2≤2*log k by linarith) (show 0≤2*ε by positivity)
  linarith only [show (∑ p∈Q,(p:ℝ)⁻¹)*log 2*log k=(∑ p∈Q,(p:ℝ)⁻¹)*log k*log 2 by ring,aux,cap']

#print axioms square_window_mass
end CunninghamChain.SeriesDeficit
