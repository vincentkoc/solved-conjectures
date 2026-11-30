import Green16CarryFreeZhaoEncoding
import Green16TrivialWeightedProfiles
import Green16BinarySidonDifferences

/-! # Zhao-free binary digit families are exactly binary Sidon codes -/

namespace Green16BinaryZhaoEquivalence

open Finset Green16 Green16BinaryDigitCollisions Green16CarryFreeZhaoEncoding
open Green16TrivialWeightedProfiles Green16BinarySidonDifferences

def family (b : ℕ) {n : ℕ} (C : Finset (Word n)) := C.image (code b)

theorem profile {n b : ℕ} (hb : 1<b) (x y z u v w : Word n) :
    IsTrivialZhaoSolution (code b x) (code b y) (code b z) (code b u) (code b v) (code b w) ↔
      (x=u ∧ y=v ∧ z=w) ∨ (x=y ∧ x=w ∧ u=v ∧ u=z) := by
  simpa only [(injective hb).eq_iff] using classification
    (code b x) (code b y) (code b z) (code b u) (code b v) (code b w)

theorem equivalence {b n : ℕ} (hb : 7≤b) (C : Finset (Word n)) :
    ZhaoSolutionFree (family b C) ↔ Green31.IsBinarySidon (C : Set (Word n)) := by
  have big : 1<b := by omega
  rw [canonical]
  constructor
  · intro free a ha u hu c hc v hv ne eq
    have inc {x} (hx : x∈C) : code b x∈family b C := mem_image_of_mem _ hx
    have h := free _ (inc ha) _ (inc ha) _ (inc hv) _ (inc hu) _ (inc hu) _ (inc hc)
      ((encoded_iff hb ..).mpr ⟨rfl,eq⟩)
    rcases (profile big ..).mp h with same|same
    · exact False.elim (ne ((zero_iff ..).mpr same.1))
    · exact ⟨same.2.1,same.2.2.2⟩
  · intro h x hx y hy z hz u hu v hv w hw eq
    obtain ⟨x,mx,rfl⟩ := mem_image.mp hx
    obtain ⟨y,my,rfl⟩ := mem_image.mp hy
    obtain ⟨z,mz,rfl⟩ := mem_image.mp hz
    obtain ⟨u,mu,rfl⟩ := mem_image.mp hu
    obtain ⟨v,mv,rfl⟩ := mem_image.mp hv
    obtain ⟨w,mw,rfl⟩ := mem_image.mp hw
    obtain ⟨p,q⟩ := (encoded_iff hb ..).mp eq
    apply (profile big ..).mpr
    by_cases zero : diff x u=0
    · exact Or.inl ⟨(zero_iff ..).mp zero,(zero_iff ..).mp (p.symm.trans zero),
        ((zero_iff ..).mp (q.symm.trans zero)).symm⟩
    · obtain ⟨xy,uv⟩ := h x mx u mu y my v mv zero p
      obtain ⟨xw,uz⟩ := h x mx u mu w mw z mz zero q
      exact Or.inr ⟨xy,xw,uv,uz⟩

end Green16BinaryZhaoEquivalence

#print axioms Green16BinaryZhaoEquivalence.equivalence
