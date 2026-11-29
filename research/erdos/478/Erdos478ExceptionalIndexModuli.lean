import Erdos478TypicalIndexModuli

/-! # Exceptional moduli for factorial decoding and for injectivity of whole classes -/
namespace Erdos478.ModularDecoding
open Finset Filter Real
noncomputable section

private theorem count_threshold {M : Finset ℕ} (f : ℕ → ℕ) (u : ℝ) :
    ((M.filter fun m => u≤(f m:ℝ)).card:ℝ)*u≤(∑ m∈M,f m:ℕ) := by
  classical
  let S := M.filter fun m => u≤(f m:ℝ)
  calc
    _ = ∑ _m∈S,u := by simp [S,nsmul_eq_mul]
    _ ≤ ∑ m∈S,(f m:ℝ) := sum_le_sum fun _ hm => (mem_filter.mp hm).2
    _ ≤ ∑ m∈M,(f m:ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.cast_nonneg _)
    _ = _ := by push_cast;rfl

theorem exceptional_decoding_moduli {ε δ η : ℝ} (he : 0<ε) (hd : 0<δ) (heta : 0<η) :
    ∀ᶠ h : ℕ in atTop,∀ p b M : ℕ,p.Prime → 0<b → b+h≤p → (h:ℝ)^(1/2+ε:ℝ)≤M →
      (((Ico M (2*M)).filter (fun m => δ*h≤(indexLoss p b h m:ℝ))).card:ℝ)<η*M := by
  filter_upwards [almost_all_decoded he (mul_pos heta hd),eventually_ge_atTop (1:ℕ)] with h total hh
  intro p b M prime pos fit scale
  have mass := (count_threshold (M:=Ico M (2*M)) (indexLoss p b h) (δ*h)).trans_lt (total p b M prime pos fit scale)
  have gt : 0<δ*(h:ℝ) := mul_pos hd (by exact_mod_cast hh)
  apply (lt_of_mul_lt_mul_right · gt.le)
  convert mass using 1;ring

theorem exceptional_noninjective_moduli {ε δ η : ℝ} (he : 0<ε) (hd : 0<δ) (heta : 0<η) :
    ∀ᶠ h : ℕ in atTop,∀ p b M : ℕ,p.Prime → 0<b → b+h≤p → (h:ℝ)^(3/4+ε:ℝ)≤M →
      let amb := fun m => (ambiguousClasses (Ico b (b+h)) (fun n => n.factorial%p) m).card
      (((Ico M (2*M)).filter (fun m => δ*m≤(amb m:ℝ))).card:ℝ)<η*M := by
  filter_upwards [almost_all_classes_injective he (mul_pos heta hd),eventually_ge_atTop (1:ℕ)] with h total hh
  intro p b M prime pos fit scale
  let amb := fun m => (ambiguousClasses (Ico b (b+h)) (fun n => n.factorial%p) m).card
  let S := Ico M (2*M)
  have sub : S.filter (fun m => δ*m≤(amb m:ℝ))⊆S.filter (fun m => δ*M≤(amb m:ℝ)) := by
    intro m hm
    obtain ⟨hm,high⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hm,(mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_Ico.mp hm).1) hd.le).trans high⟩
  have posM : 0<(M:ℝ) := (rpow_pos_of_pos (by exact_mod_cast hh : 0<(h:ℝ)) _).trans_le scale
  have gt : 0<δ*(M:ℝ) := mul_pos hd posM
  have mass := (count_threshold (M:=S) amb (δ*M)).trans_lt (total p b M prime pos fit scale)
  apply lt_of_le_of_lt ((Nat.cast_le (α:=ℝ)).mpr (card_le_card sub))
  apply (lt_of_mul_lt_mul_right · gt.le)
  convert mass using 1;ring

#print axioms exceptional_decoding_moduli
#print axioms exceptional_noninjective_moduli
end
end Erdos478.ModularDecoding
