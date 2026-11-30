import HyperperfectLogPowers
import research.arxiv.«1104.1579».CunninghamBrunSieve
import Batteries.Tactic.OpenPrivate

/-! # Convergence of every fixed logarithmic reciprocal moment over hyperperfect integers -/

open Finset Real Filter CunninghamChain
open private summable_of_power_blocks from research.arxiv.«1104.1579».CunninghamBrunSieve
namespace HyperperfectNumber.Population

open scoped Classical in
noncomputable def mass (β : ℝ) (p : ℕ) : ℝ :=
  if (∃ k, IsHyperperfect k p) then (log p)^β / p else 0

theorem mass_nonneg (p : ℕ) (β : ℝ) : 0 ≤ mass β p := by
  unfold mass
  split_ifs
  · exact div_nonneg (rpow_nonneg (log_natCast_nonneg _) _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem block_mass {j : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    ∑ p ∈ Ico (2^j) (2^(j+1)), mass β p ≤
      ((population (2^(j+1))).card:ℝ)*(log ((2:ℝ)^(j+1)))^β/2^j := by
  classical
  let Q := (Ico (2^j) (2^(j+1))).filter (fun n ↦ ∃ k, IsHyperperfect k n)
  have sub : Q ⊆ population (2^(j+1)) := by
    intro p hp
    obtain ⟨hi,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(show 0 < (2:ℕ)^j by positivity).trans_le (mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.le⟩,h⟩
  have lp : 0 ≤ log ((2:ℝ)^(j+1)) := log_nonneg (one_le_pow₀ (by norm_num))
  have same : (∑ p ∈ Ico (2^j) (2^(j+1)), mass β p) =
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

theorem weighted_reciprocals {β : ℝ} (hβ : 0 ≤ β) : Summable (mass β) := by
  let t : ℝ := 2
  let s : ℝ := β+t
  let C : ℝ := 3
  have gt : 1 < t := by norm_num [t]
  have rate := all_log_powers s
  apply summable_of_power_blocks (fun p => mass_nonneg p β) 2 (by decide)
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
  have nn := sum_nonneg (s:=Ico (2^j) (2^(j+1))) fun p _ => mass_nonneg p β
  rw [Real.norm_eq_abs,abs_of_nonneg nn]
  have bound := block_mass (j:=j) hβ
  rw [lpow] at bound
  apply bound.trans
  push_cast at h
  rw [lpow,pow_succ (2:ℝ)] at h
  have c : L^β*L^t=L^s := by rw [← rpow_add lp]
  have reduce : ((population (2^(j+1))).card:ℝ)*L^β/(2:ℝ)^j ≤ C*2/L^t := by
    rw [div_le_div_iff₀ (by positivity) (rpow_pos_of_pos lp _),mul_assoc,c]
    dsimp [C]
    linarith only [h]
  refine reduce.trans_eq ?_
  dsimp only [D,L]
  rw [mul_rpow pos.le lg.le,rpow_neg pos.le]
  ring

open scoped Classical in
theorem reciprocals : Summable (fun n : ℕ => if ∃ k, IsHyperperfect k n then (n:ℝ)⁻¹ else 0) := by
  classical
  have h := weighted_reciprocals (β:=0) le_rfl
  convert h using 1
  funext n
  simp [mass,one_div]

end HyperperfectNumber.Population

#print axioms HyperperfectNumber.Population.mass_nonneg
#print axioms HyperperfectNumber.Population.block_mass
#print axioms HyperperfectNumber.Population.weighted_reciprocals
#print axioms HyperperfectNumber.Population.reciprocals
