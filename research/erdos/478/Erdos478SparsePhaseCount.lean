import Erdos478SeparatedPhaseInformation
import Erdos478CyclicShortReturn

/-! # The number of index classes with small factorial-residue entropy -/
namespace Erdos478.SpacedPhases
open Finset Real
noncomputable section

/-- Classes are indexed by their offset from the start of the interval. -/
def lowOffsets (p b h m : ℕ) (t : ℝ) :=
  (range m).filter (fun a => fullEntropy p b h m ((b+a)%m)≤t)

/-- The finite estimate has no additive allowance for a single poorly distributed class. -/
theorem sparse_class_count {p b h m : ℕ} (hp : p.Prime) (hm : 0<m)
    (fit : b+h≤p) (big : 2≤h/m) (t : ℝ) :
    let k := h/m-1
    let S := lowOffsets p b h m t
    (S.card:ℝ)*k ≤ m*exp (2*((k:ℝ)+2)*t/k) := by
  let k := h/m-1
  let S := lowOffsets p b h m t
  have pk : (0:ℝ)<k := by exact_mod_cast (show 0<k by dsimp [k];omega)
  have pm : (0:ℝ)<m := by exact_mod_cast hm
  change (S.card:ℝ)*k ≤ m*exp (2*((k:ℝ)+2)*t/k)
  rcases S.eq_empty_or_nonempty with empty|hne
  · rw [empty,card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨a,ha,l,hl,hperiod,hls,hr⟩ := short_return hm S (filter_subset ..) hne
  obtain ⟨har,elow⟩ := mem_filter.mp ha
  have ehigh := (mem_filter.mp hr).2
  change fullEntropy p b h m ((b+((a+l)%m))%m)≤t at ehigh
  rw [Nat.add_mod_mod,←Nat.add_assoc] at ehigh
  have core := two_full_classes hp hm (mem_range.mp har) hl hperiod fit big
  change (k:ℝ)*(log k-log l)≤(k+2:ℕ)*
    (fullEntropy p b h m ((b+a)%m)+fullEntropy p b h m ((b+a+l)%m)) at core
  have bounds := mul_le_mul_of_nonneg_left (add_le_add elow ehigh) (by positivity : (0:ℝ)≤(k+2:ℕ))
  push_cast at core bounds
  have L : log k-log l≤2*((k:ℝ)+2)*t/k := (le_div_iff₀ pk).mpr (by linarith only [core,bounds])
  have pl : (0:ℝ)<l := by exact_mod_cast hl
  rw [←log_div pk.ne' pl.ne'] at L
  have sm := (log_le_iff_le_exp (div_pos pk pl)).mp L
  have rat := (div_le_iff₀ pl).mp sm
  have count : (S.card:ℝ)*l≤m := by exact_mod_cast ((Nat.mul_comm S.card l).trans_le hls)
  calc
    _ ≤ (S.card:ℝ)*(exp (2*((k:ℝ)+2)*t/k)*l) := mul_le_mul_of_nonneg_left rat (Nat.cast_nonneg _)
    _ = ((S.card:ℝ)*l)*exp (2*((k:ℝ)+2)*t/k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right count (exp_pos _).le

#print axioms sparse_class_count
end
end Erdos478.SpacedPhases
