import Erdos478DyadicWindowBudget
import Erdos478PrimeSpacingCount

/-! # A finite prime-count bound for the normalized worst-window moment -/
namespace Erdos478.PrimeSpacing
open Real Finset
open scoped Classical
noncomputable section

def MomentGood (c : ℝ) (p : ℕ) := binSum p p*p≤(log p)^c

def momentExceptions (c : ℝ) (X : ℕ) := (Nat.primesLE X).filter fun p => ¬MomentGood c p

theorem binSum_mono (p : ℕ) : Monotone (binSum p) := by
  intro u v huv
  apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (Nat.log_mono_right huv)))
  intro j _ _
  exact weight_nonneg p (2^j)

private theorem binSum_nonneg (p X : ℕ) : 0≤binSum p X := sum_nonneg fun _ _ => weight_nonneg ..

private theorem high_cost {c : ℝ} (hc : 0≤c) {X : ℕ} (hx : 2≤X) :
    let L := log (sqrt (X:ℝ))
    let B := (momentExceptions c X).filter fun p : ℕ => sqrt (X:ℝ)≤(p:ℝ)
    (L^c/X)*((B.card:ℝ)*L) ≤ (384/log 2)*(log X)^2 := by
  let L := log (sqrt (X:ℝ))
  let B := (momentExceptions c X).filter fun p : ℕ => sqrt (X:ℝ)≤(p:ℝ)
  have x : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have lpos : 0<L := by dsimp [L];rw [log_sqrt (Nat.cast_nonneg X)];exact half_pos (log_pos x)
  have per (p : ℕ) (hp : p∈B) : L^c/X*L≤binSum p X*log p := by
    obtain ⟨hm,hi⟩ := mem_filter.mp hp
    obtain ⟨pm,bad⟩ := mem_filter.mp hm
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp pm
    have ll : L≤log p := log_le_log (sqrt_pos.mpr (by linarith)) hi
    have exp := Real.rpow_le_rpow lpos.le ll hc
    have above := (lt_of_not_ge bad).le
    have upper : binSum p p*p≤binSum p X*X := mul_le_mul (binSum_mono p le) (by exact_mod_cast le)
      (Nat.cast_nonneg _) (binSum_nonneg p X)
    exact mul_le_mul ((div_le_iff₀ (by linarith : (0:ℝ)<X)).mpr (exp.trans (above.trans upper)))
      ll lpos.le (binSum_nonneg p X)
  change L^c/X*((B.card:ℝ)*L)≤_
  have h := (sum_le_sum per).trans (all_bins_budget B hx)
  rw [sum_const,nsmul_eq_mul] at h
  linarith only [h]

def momentCost (c : ℝ) (X : ℕ) : ℝ := (384/log 2)*X*(log X)^2/(log X/2)^c

theorem exception_count {c : ℝ} (hc : 0≤c) {X : ℕ} (hx : 2≤X) :
    ((momentExceptions c X).card:ℝ)*log X≤(sqrt X+1)*log X+2*momentCost c X := by
  apply count_from_high (by omega)
  obtain h := high_cost hc hx
  dsimp only at h
  rw [log_sqrt (Nat.cast_nonneg X)] at h ⊢
  have x : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have pos : 0<(log (X:ℝ)/2)^c := Real.rpow_pos_of_pos (half_pos (log_pos x)) _
  rw [momentCost,le_div_iff₀ pos]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ)<X)] at h
  linarith only [h]

#print axioms MomentGood
#print axioms momentExceptions
#print axioms binSum_mono
#print axioms momentCost
#print axioms exception_count
end
end Erdos478.PrimeSpacing
