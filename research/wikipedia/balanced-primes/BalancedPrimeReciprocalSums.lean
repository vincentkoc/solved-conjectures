import BalancedPrimeValueCounts
import research.arxiv.«1104.1579».CunninghamBrunSieve
import Batteries.Tactic.OpenPrivate

/-! # Convergence of log-weighted reciprocal sums over balanced primes of fixed order -/

open Finset Real Filter CunninghamChain
open private summable_of_power_blocks from research.arxiv.«1104.1579».CunninghamBrunSieve
namespace BalancedPrimes.WindowCount

open scoped Classical in
noncomputable def mass (k : ℕ) (β : ℝ) (p : ℕ) : ℝ :=
  if balancedValue k p then (log p)^β / p else 0

theorem mass_nonneg (k p : ℕ) (β : ℝ) : 0 ≤ mass k β p := by
  unfold mass
  split_ifs
  · exact div_nonneg (rpow_nonneg (log_natCast_nonneg _) _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem block_mass {k j : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    ∑ p ∈ Ico (2^j) (2^(j+1)), mass k β p ≤
      ((primeValues k (2^(j+1))).card:ℝ)*(log ((2:ℝ)^(j+1)))^β/2^j := by
  classical
  let Q := (Ico (2^j) (2^(j+1))).filter (balancedValue k)
  have sub : Q ⊆ primeValues k (2^(j+1)) := by
    intro p hp
    obtain ⟨hi,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hi).2,h⟩
  have lp : 0 ≤ log ((2:ℝ)^(j+1)) := log_nonneg (one_le_pow₀ (by norm_num))
  have same : (∑ p ∈ Ico (2^j) (2^(j+1)), mass k β p) =
      ∑ p ∈ Q, (log p)^β/(p:ℝ) := by simp [Q,mass,sum_filter]
  rw [same]
  calc
    _ ≤ ∑ _p ∈ Q, (log ((2:ℝ)^(j+1)))^β/(2:ℝ)^j := by
      apply sum_le_sum
      intro p hp
      obtain ⟨lo,hi⟩ := mem_Ico.mp (mem_filter.mp hp).1
      have pos : 0<(p:ℝ) := by exact_mod_cast ((by positivity : 0<(2:ℕ)^j).trans_le lo)
      have up : (p:ℝ) ≤ (2:ℝ)^(j+1) := by exact_mod_cast hi.le
      exact div_le_div₀ (rpow_nonneg lp _) (rpow_le_rpow (log_natCast_nonneg _) (log_le_log pos up) hβ)
        (by positivity) (by exact_mod_cast lo)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_le_card sub) (rpow_nonneg lp β)) (by positivity)

theorem weighted_reciprocals {k : ℕ} (hk : 0<k) {β : ℝ} (hβ : 0 ≤ β) (lt : β<1/(2*(k:ℝ))) :
    Summable (mass k β) := by
  let a := spanPower k
  let s := (a+(1+β))/2
  let t := s-β
  have mid : 1+β<a := by dsimp [a,spanPower]; linarith only [lt]
  have sl : s<a := by dsimp [s]; linarith only [mid]
  have tp : 1<t := by dsimp [t,s]; linarith only [mid]
  obtain ⟨C,cp,rate⟩ := value_power hk sl
  apply summable_of_power_blocks (fun p => mass_nonneg k p β) 2 (by decide)
  let D := C*2/(log 2)^t
  have lg : 0<log (2:ℝ) := log_pos (by norm_num)
  have summ : Summable (fun j : ℕ => D*((j+1:ℕ):ℝ)^(-t)) := by
    have base := Real.summable_nat_rpow.mpr (show -t < -1 by linarith)
    exact ((summable_nat_add_iff 1).2 base).mul_left D
  apply Summable.of_norm_bounded_eventually summ
  have gr : Tendsto (fun j : ℕ => (2:ℕ)^(j+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))).comp (tendsto_add_atTop_nat 1)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [gr.eventually rate] with j h
  have pos : 0<((j+1:ℕ):ℝ) := by positivity
  let L : ℝ := (j+1:ℕ)*log 2
  have lp : 0<L := mul_pos pos lg
  have lpow : log ((2:ℝ)^(j+1))=L := log_pow ..
  have nn := sum_nonneg (s:=Ico (2^j) (2^(j+1))) fun p _ => mass_nonneg k p β
  rw [Real.norm_eq_abs,abs_of_nonneg nn]
  have bound := block_mass (k:=k) (j:=j) hβ
  rw [lpow] at bound
  apply bound.trans
  push_cast at h
  rw [lpow,pow_succ (2:ℝ)] at h
  have c : L^β*L^t=L^s := by rw [← rpow_add lp]; dsimp [t]; congr 1; ring
  have reduce : ((primeValues k (2^(j+1))).card:ℝ)*L^β/(2:ℝ)^j ≤ C*2/L^t := by
    rw [div_le_div_iff₀ (by positivity) (rpow_pos_of_pos lp _),mul_assoc,c]
    linarith only [h]
  refine reduce.trans_eq ?_
  dsimp only [D,L]
  rw [mul_rpow pos.le lg.le,rpow_neg pos.le]
  ring

open scoped Classical in
theorem reciprocals {k : ℕ} (hk : 0<k) :
    Summable (fun p : ℕ => if balancedValue k p then (p:ℝ)⁻¹ else 0) := by
  classical
  have h := weighted_reciprocals hk (β:=0) le_rfl (by positivity)
  convert h using 1
  funext p
  simp [mass,one_div]

end BalancedPrimes.WindowCount

#print axioms BalancedPrimes.WindowCount.mass_nonneg
#print axioms BalancedPrimes.WindowCount.block_mass
#print axioms BalancedPrimes.WindowCount.weighted_reciprocals
#print axioms BalancedPrimes.WindowCount.reciprocals
