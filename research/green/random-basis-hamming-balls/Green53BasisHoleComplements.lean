import Green53RandomBasisHoles

/-! # Affine holes and a common subspace in every corresponding complement sumset -/

open scoped Pointwise

open Finset
namespace Green53BasisHoles

local notation "F" => ZMod 2

theorem complement_doubles {n K Q : ℕ} {bases : Fin K → Frame n} (good : uniform_hole Q bases) :
    ∃ H : Submodule F (Cube n), n ≤ 2*(Q*Q)*Module.finrank F H ∧
      ∀ centres : Fin K → Cube n, ∀ C : Set (Cube n),
        (∀ z, (∀ i, n/2+n/Q < hammingDist (bases i z) (bases i (centres i))) → z∈C) →
        (∃ S : AffineSubspace F (Cube n), (S : Set (Cube n)).Nonempty ∧ S.direction=H ∧ (S : Set (Cube n))⊆C) ∧
        (H : Set (Cube n)) ⊆ C+C := by
  obtain ⟨H,dim,locate⟩ := good
  refine ⟨H,dim,?_⟩
  intro centres C contains
  obtain ⟨x,clear⟩ := locate centres
  have inside (h : Cube n) (hh : h∈H) : x+h∈C := contains _ (clear h hh)
  refine ⟨⟨AffineSubspace.mk' x H,⟨x,AffineSubspace.self_mem_mk' ..⟩,AffineSubspace.direction_mk' ..,?_⟩,?_⟩
  · intro z hz
    have h : z-x∈H := AffineSubspace.mem_mk'.mp hz
    simpa only [add_sub_cancel] using inside (z-x) h
  · intro h hh
    have base : x∈C := by simpa using inside 0 H.zero_mem
    exact ⟨x,base,x+h,inside h hh,by change x+(x+h)=h; rw [← add_assoc,ZModModule.add_self,zero_add]⟩

end Green53BasisHoles

#print axioms Green53BasisHoles.complement_doubles
