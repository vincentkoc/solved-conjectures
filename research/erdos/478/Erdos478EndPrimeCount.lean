import Erdos478EndValuationBudget
import Erdos478PrimeSpacingDensity

/-! # Counting primes with a large loss at any of the two-ended depths -/
namespace Erdos478.EndWindows
open Finset Real Filter Topology
open scoped Classical
noncomputable section

def Excess (N : ℕ → ℕ) (W : ℕ → ℝ) (p : ℕ) : Prop :=
  ∃ H, 0<H ∧ H+1<p ∧ H≤N p ∧ (H:ℝ)≤W p*(2*H-(endValues p H).card:ℕ)

def exceptions (N : ℕ → ℕ) (W : ℕ → ℝ) (X : ℕ) :=
  (Nat.primesLE X).filter (Excess N W)

def cost (N : ℕ → ℕ) (W : ℕ → ℝ) (X : ℕ) :=
  W X*(8*(N X:ℝ)^2*log (2*(N X:ℝ)))

theorem high_count {N : ℕ → ℕ} {W : ℕ → ℝ} (nmono : Monotone N) (wmono : Monotone W)
    (wn : ∀ p,0≤W p) {X : ℕ} (nx : 0<N X) {Y : ℝ} (yp : 0<Y) :
    (((exceptions N W X).filter fun p : ℕ => Y≤p).card:ℝ)*log Y≤cost N W X := by
  let Q := (exceptions N W X).filter fun p : ℕ => Y≤p
  have single (p : ℕ) (pm : p∈Q) : log Y≤W X*(totalMass p (N X)*log p) := by
    obtain ⟨exc,py⟩ := mem_filter.mp pm
    obtain ⟨pr,ex⟩ := mem_filter.mp exc
    obtain ⟨le,hp⟩ := Nat.mem_primesLE.mp pr
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨H,hh,valid,hN,large⟩ := ex
    have hreal : (0:ℝ)<H := by exact_mod_cast hh
    have rel := relative_loss hh valid (hN.trans (nmono le))
    let L := 2*H-(endValues p H).card
    have wloss : 1≤W p*((L:ℝ)/H) := by
      rw [←mul_div_assoc,le_div_iff₀ hreal,one_mul]
      exact large
    have weight : 1≤W X*totalMass p (N X) := wloss.trans
      (mul_le_mul (wmono le) rel (div_nonneg (Nat.cast_nonneg _) hreal.le) (wn X))
    have ll := log_le_log yp py
    have lp : 0≤log (p:ℝ) := log_nonneg (by exact_mod_cast hp.one_le)
    have high := mul_le_mul_of_nonneg_right weight lp
    linarith only [ll,high]
  have bound := sum_le_sum single
  rw [sum_const,nsmul_eq_mul,←mul_sum] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (total_budget Q nx) (wn X))

/-- Simple sufficient condition for a relative-density-zero exception set.
The bad event already includes a maximum over all admissible depths. -/
theorem exception_density {N : ℕ → ℕ} {W : ℕ → ℝ} (nmono : Monotone N) (wmono : Monotone W)
    (wn : ∀ p,0≤W p) (positive : ∀ᶠ X : ℕ in atTop,0<N X)
    (growth : Tendsto (fun X : ℕ => cost N W X/X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((exceptions N W X).card:ℝ)/X.primeCounting) atTop (𝓝 0) := by
  apply PrimeSpacing.density_zero_of_count _ growth
  filter_upwards [positive,eventually_ge_atTop 2] with X nx hx
  apply PrimeSpacing.count_from_high (by omega)
  exact high_count nmono wmono wn nx (sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))

/-- To detect a single excess repeat, use N itself as the multiplier. -/
theorem excess_exact_iff (N : ℕ → ℕ) (p : ℕ) :
    Excess N (fun q => (N q:ℝ)) p ↔ ∃ H, 0<H ∧ H+1<p ∧ H≤N p ∧ (endValues p H).card<2*H := by
  constructor
  · rintro ⟨H,hh,val,hn,ld⟩
    refine ⟨H,hh,val,hn,?_⟩
    by_contra! ge
    rw [Nat.sub_eq_zero_of_le ge,Nat.cast_zero,mul_zero] at ld
    exact (not_le_of_gt (Nat.cast_pos.mpr hh)) ld
  · rintro ⟨H,hh,val,hn,lt⟩
    refine ⟨H,hh,val,hn,?_⟩
    have pos : 1≤2*H-(endValues p H).card := by omega
    have sz := Nat.mul_le_mul_left (N p) pos
    have bound : H≤N p*(2*H-(endValues p H).card) := hn.trans (by simpa using sz)
    change (H:ℝ)≤(N p:ℝ)*((2*H-(endValues p H).card:ℕ):ℝ)
    rw [←Nat.cast_mul]
    exact Nat.cast_le.mpr bound

#print axioms high_count
#print axioms exception_density
#print axioms excess_exact_iff
end
end Erdos478.EndWindows
