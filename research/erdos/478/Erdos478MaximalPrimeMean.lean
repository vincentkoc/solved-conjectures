import Erdos478WorstWindowSpanBound
import Erdos478EndpointPrimeDensity

/-! A finite first moment for the largest excess deficit at each ordinary prime. -/
namespace Erdos478.MaximalWindows
open Finset Real
open scoped Classical
noncomputable section

def primeMean (X : ℕ) (f : ℕ→ℝ) : ℝ := (∑ p∈Nat.primesLE X,f p)/X.primeCounting

theorem mean_nonneg {X : ℕ} {f : ℕ→ℝ} (pos : ∀ p∈Nat.primesLE X,0≤f p) :
    0≤primeMean X f := div_nonneg (sum_nonneg pos) (Nat.cast_nonneg _)

theorem mean_from_span_bound {X B r : ℕ} (large : 2≤X) (bp : 0<B) (rp : 0<r)
    (f : ℕ→ℝ) {L₀ : ℝ} (nn : 0≤L₀) (lowCap : ∀ p∈Nat.primesLE X,(p:ℝ)<sqrt X → f p≤L₀)
    (highCap : ∀ p∈Nat.primesLE X,sqrt (X:ℝ)≤p → f p≤2/(r:ℝ)+B/(r:ℝ)^2+spanMass p B r) :
    primeMean X f ≤ L₀*((sqrt (X:ℝ)+1)/X.primeCounting)+(2/(r:ℝ)+B/(r:ℝ)^2)+
        288*B*(r:ℝ)^3*log (2*(B:ℝ)+1)/(X.primeCounting*log X) := by
  let P := Nat.primesLE X
  let high := P.filter fun p : ℕ => sqrt (X:ℝ)≤(p:ℝ)
  let low := P \ high
  let A : ℝ := 2/(r:ℝ)+B/(r:ℝ)^2
  let cost : ℝ := 144*B*(r:ℝ)^3*log (2*(B:ℝ)+1)
  have xx : (1:ℝ)<X := by exact_mod_cast (by omega : 1<X)
  have L := log_pos xx
  have primeCount : 0<X.primeCounting := by
    rw [←Nat.primesLE_card_eq_primeCounting]
    exact card_pos.mpr ⟨2,Nat.mem_primesLE.mpr ⟨large,Nat.prime_two⟩⟩
  have pp : (0:ℝ)<X.primeCounting := Nat.cast_pos.mpr primeCount
  have within : high⊆P := filter_subset ..
  have sc : low⊆range (⌊sqrt (X:ℝ)⌋₊+1) := by
    intro p h
    obtain ⟨hp,nh⟩ := mem_sdiff.mp h
    have lt : (p:ℝ)<sqrt X := lt_of_not_ge fun ge => nh (mem_filter.mpr ⟨hp,ge⟩)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor lt.le))
  have small : ∑ p∈low,f p≤(sqrt X+1)*L₀ := by
    have sumcap := sum_le_sum (s:=low) (fun p hp => lowCap p (mem_sdiff.mp hp).1
      (lt_of_not_ge fun ge => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,ge⟩)))
    have card := card_le_card sc
    rw [card_range] at card
    simp only [sum_const,nsmul_eq_mul] at sumcap
    apply sumcap.trans
    have rc : (low.card:ℝ)≤(⌊sqrt (X:ℝ)⌋₊:ℝ)+1 := by exact_mod_cast card
    exact mul_le_mul_of_nonneg_right (by linarith only [rc,Nat.floor_le (sqrt_nonneg (X:ℝ))]) nn
  have weighted (p : ℕ) (hp : p∈high) : spanMass p B r*(log X/2)≤spanMass p B r*log p := by
    have ge := (mem_filter.mp hp).2
    have ll := log_le_log (sqrt_pos.mpr (by linarith : (0:ℝ)<X)) ge
    rw [log_sqrt (Nat.cast_nonneg X)] at ll
    exact mul_le_mul_of_nonneg_left ll (span_nonneg ..)
  have raw := (sum_le_sum weighted).trans (span_budget high bp rp)
  rw [←sum_mul] at raw
  have highMass : ∑ p∈high,spanMass p B r≤2*cost/log X := (le_div_iff₀ L).mpr (by
    change (∑ p∈high,spanMass p B r)*(log X/2)≤cost at raw
    linarith only [raw])
  have per (p : ℕ) (hp : p∈high) : f p≤A+spanMass p B r :=
    highCap p (within hp) (mem_filter.mp hp).2
  have big := sum_le_sum per
  rw [sum_add_distrib] at big
  simp only [sum_const,nsmul_eq_mul] at big
  have cnt : (high.card:ℝ)≤X.primeCounting := by
    exact_mod_cast ((card_le_card within).trans_eq (Nat.primesLE_card_eq_primeCounting X))
  have pop := mul_le_mul_of_nonneg_right cnt (show 0≤A by dsimp only [A];positivity)
  have sumSplit := sum_sdiff (f:=f) within
  have combined : ∑ p∈P,f p≤(sqrt X+1)*L₀+X.primeCounting*A+2*cost/log X := by
    change (∑ p∈low,f p)+(∑ p∈high,f p)=∑ p∈P,f p at sumSplit
    linarith only [sumSplit,small,big,pop,highMass]
  unfold primeMean
  apply (div_le_div_of_nonneg_right combined pp.le).trans_eq
  dsimp only [A,cost];field_simp;ring

theorem finite_maximal_mean {X B r : ℕ} (large : 2≤X) (bp : 0<B) (rp : 0<r)
    (b : ℕ→ℕ) (limit : ∀ p∈Nat.primesLE X,sqrt (X:ℝ)≤p → b p≤B) :
    primeMean X (fun p => maximalLoss p (b p)) ≤
      (sqrt (X:ℝ)+1)/X.primeCounting+(2/(r:ℝ)+B/(r:ℝ)^2)+
        288*B*(r:ℝ)^3*log (2*(B:ℝ)+1)/(X.primeCounting*log X) := by
  simpa only [one_mul] using mean_from_span_bound large bp rp (fun p => maximalLoss p (b p))
    (by norm_num : (0:ℝ)≤1) (fun p _ _ => maximal_le_one p _) (fun p hp hi =>
      (maximal_mono p (limit p hp hi)).trans (maximal_span_bound (Nat.mem_primesLE.mp hp).2 rp))

#print axioms mean_from_span_bound
#print axioms primeMean
#print axioms mean_nonneg
#print axioms finite_maximal_mean
end
end Erdos478.MaximalWindows