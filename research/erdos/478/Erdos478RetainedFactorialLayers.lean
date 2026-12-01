import Erdos478HalfSizeRestrictionBounds

/-! Uniform fixed-size restrictions of the positive factorial interval.
The finite bound holds simultaneously at every density at least one half. -/
namespace Erdos478.IndexRestrictions
open Finset
open scoped Classical

theorem deficient_down {p r : ℕ} {A B : Finset ℕ} (sub : A⊆B) (bad : deficient p r B) : deficient p r A := by
  let f (i : ℕ) := i.factorial%p
  have loss : (B.image f).card≤(A.image f).card+(B\A).card := calc
    _ = ((A.image f)∪((B\A).image f)).card := by rw [←image_union,union_sdiff_of_subset sub]
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  rw [card_sdiff_of_subset sub] at loss
  have le := card_le_card sub
  change B.card<(B.image f).card+r at bad
  change A.card<(A.image f).card+r
  omega

noncomputable def layerFailure (p m r : ℕ) : ℝ :=
  ((layer (Ico 1 p) (deficient p r) m).card:ℝ)/(p-1).choose m

theorem layer_vs_uniform (p r : ℕ) {m : ℕ} (hm : m≤p-1) (half : p-1≤2*m+1) :
    layerFailure p m r≤2*(((badSubsets p r).card:ℝ)/2^(p-1)) := by
  have size : (Ico 1 p).card=p-1 := Nat.card_Ico _ _
  have quantity := hereditary_half_bound (Ico 1 p) (deficient p r) (fun sub h ↦ deficient_down sub h)
    (size.symm ▸ hm) (size.symm ▸ half)
  change (layer (Ico 1 p) (deficient p r) m).card*2^(Ico 1 p).card≤2*(badSubsets p r).card*(Ico 1 p).card.choose m at quantity
  rw [size] at quantity
  have q : ((layer (Ico 1 p) (deficient p r) m).card : ℝ)*2^(p-1)≤
    2*((badSubsets p r).card:ℝ)*((p-1).choose m:ℝ) := by exact_mod_cast quantity
  have pos : 0<((p-1).choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  rw [layerFailure,div_le_iff₀ pos]
  apply (le_div_iff₀' (by positivity : 0<(2:ℝ)^(p-1))).mpr (by simpa [mul_comm,mul_left_comm] using q) |>.trans_eq
  ring

theorem fixed_size_shortfall {p H : ℕ} {s : Finset ℕ} (hp : p.Prime) (bound : ∀ k∈s,k≤H)
    (cut : (2*H+2)^(H^2)<p) {m : ℕ} (hm : m≤p-1) (half : p-1≤2*m+1) (r : ℕ) :
    layerFailure p m r≤2*2^r*(7/8:ℝ)^(edges s p).card := by
  have le := layer_vs_uniform p r hm half
  exact le.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (uniform_bad_fraction hp bound cut r) (by norm_num : (0:ℝ)≤2))

theorem eighth_tail {p H : ℕ} {s : Finset ℕ} (hp : p.Prime) (bound : ∀ k∈s,k≤H)
    (cut : (2*H+2)^(H^2)<p) {m : ℕ} (hm : m≤p-1) (half : p-1≤2*m+1)
    {r : ℕ} (many : 8*r≤(edges s p).card) : layerFailure p m r≤2*(7/10:ℝ)^r := by
  apply (fixed_size_shortfall hp bound cut hm half r).trans
  have power := pow_le_pow_of_le_one (by norm_num : 0≤(7/8:ℝ)) (by norm_num : (7/8:ℝ)≤1) many
  calc
    _ ≤ 2*2^r*(7/8:ℝ)^(8*r) := mul_le_mul_of_nonneg_left power (by positivity)
    _ = 2*(2*(7/8:ℝ)^8)^r := by rw [pow_mul,mul_pow];ring
    _ ≤ _ := by gcongr;norm_num

#print axioms deficient_down
#print axioms layerFailure
#print axioms layer_vs_uniform
#print axioms fixed_size_shortfall
#print axioms eighth_tail
end Erdos478.IndexRestrictions
