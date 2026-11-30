import Green51OptimalCarrierGuess
import Green51HyperplaneQueryDistance
import Green51HiddenFlatSampling

/-! # Optimal identification and testing distance for the same hidden hyperplane -/

open scoped Pointwise

namespace Green51AdaptiveFlatIdentification
open Finset Green53BasisHoles Green51HiddenFlatSampling Green51FlatMultiplicityLaw
open scoped Classical Pointwise

noncomputable def physicalOptimum {n : ℕ} (h : ℕ) (A : Finset (Cube (n+2))) : ℝ :=
  ((occupied (fun a : Fin h → Cube (n+2) => votes (fun s : ↥(surviving A) => s.val) a)):ℝ)/
    ((contained 1 A:ℝ)*(2*(2:ℝ)^n)^h)

theorem physical_decoder {n : ℕ} (h : ℕ) (A : Finset (Cube (n+2))) (pos : 0< contained 1 A) :
    (∀ g : (Fin h → Cube (n+2)) → ↥(surviving A),
      (correct (votes (fun s : ↥(surviving A) => s.val)) g:ℝ)/((contained 1 A:ℝ)*(2*(2:ℝ)^n)^h)≤ physicalOptimum h A) ∧
    ∃ g : (Fin h → Cube (n+2)) → ↥(surviving A),
      (correct (votes (fun s : ↥(surviving A) => s.val)) g:ℝ)/((contained 1 A:ℝ)*(2*(2:ℝ)^n)^h)=physicalOptimum h A := by
  let s := fun H : ↥(surviving A) => H.val
  have count : Fintype.card ↥(surviving A)=contained 1 A := Fintype.card_coe ..
  letI : Nonempty ↥(surviving A) := Fintype.card_pos_iff.mp (count ▸ pos)
  refine ⟨fun g => ?_,?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hits_le_support (votes s) g) (by positivity)
  · obtain ⟨g,e⟩ := decoder_attains (fun a : Fin h → Cube (n+2) => votes s a)
    exact ⟨g,by change (correct (votes s) g:ℝ)/_=(occupied (fun a : Fin h → Cube (n+2) => votes s a):ℝ)/_;rw [e]⟩

theorem physical_identity {n h : ℕ} (hp : 0< h) (A : Finset (Cube (n+2))) (pos : 0< contained 1 A)
    {w : Cube (n+2)} (hw : w∉A+A) :
    physicalOptimum h A=(2:ℝ)^h/(contained 1 A:ℝ)*(1-distance h A) := by
  let D := (A+A)ᶜ
  have mem : w∈D := mem_compl.mpr hw
  have same : avoiding D=surviving A := avoiding_complement A
  have card : Fintype.card ↥(avoiding D)=contained 1 A := by rw [Fintype.card_coe,same];rfl
  letI : Nonempty ↥(avoiding D) := Fintype.card_pos_iff.mp (card ▸ pos)
  have size : Fintype.card (Cube (n+2))=2*(2*2^n) := by rw [space_size];ring
  have half (s : ↥(avoiding D)) : s.val.card=2*2^n := survivor_size A ⟨s.val,same ▸ s.property⟩
  let v := fun s : ↥(avoiding D) => s.val
  have mass := unit_mean h _ v half size
  have var := variation_exact D mem hp mass
  have e := exact_gain h (2*2^n) v (by positivity) size
  rw [←var] at e
  unfold optimum at e
  rw [card] at e
  push_cast at e
  unfold physicalOptimum distance
  rw [←same]
  exact e

end Green51AdaptiveFlatIdentification

#print axioms Green51AdaptiveFlatIdentification.physical_decoder
#print axioms Green51AdaptiveFlatIdentification.physical_identity
