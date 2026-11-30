import Green51QuotientFibreTrials
import Green53SmallAffineAvoidance

/-! # Distinct affine flats as finite sets of points -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Finset Green53BasisHoles Green51FixedCodimensionFlats Module
open scoped Classical

noncomputable def flatFamily (d r : ℕ) : Finset (Finset (Cube d)) :=
  ((univ : Finset (Hom d r)).filter (fun f : Hom d r => Function.Surjective f)).biUnion
    (fun f => (univ : Finset (Cube r)).image (fibre f))

theorem mem_family {d r : ℕ} {s : Finset (Cube d)} : s∈flatFamily d r ↔
    ∃ f : Hom d r,Function.Surjective f ∧ ∃ y : Cube r,fibre f y=s := by
  simp only [flatFamily,mem_biUnion,mem_filter,mem_univ,true_and,mem_image]

theorem family_size (d r : ℕ) : (flatFamily d r).card≤2^(r*d)*2^r := by
  unfold flatFamily
  apply card_biUnion_le.trans
  have cap (f : Hom d r) : ((univ : Finset (Cube r)).image (fibre f)).card≤2^r := by
    simpa [Cube,Fintype.card_fun,ZMod.card] using card_image_le (f:=fibre f) (s:=(univ : Finset (Cube r)))
  apply (sum_le_sum (fun f _ => cap f)).trans
  simp only [sum_const,nsmul_eq_mul]
  apply Nat.mul_le_mul_right
  simpa [map_count] using card_le_card (filter_subset (fun f : Hom d r => Function.Surjective f) univ)

theorem forward_face {d r : ℕ} (f : Hom d r) (onto : Function.Surjective f) (y : Cube r) :
    ∃ S : AffineSubspace (ZMod 2) (Cube d),(S : Set (Cube d)).Nonempty ∧
      finrank (ZMod 2) S.direction+r=d ∧ (↑(fibre f y) : Set (Cube d))=S := by
  obtain ⟨p,rfl⟩ := onto y
  let S := AffineSubspace.mk' p f.ker
  have hp : p∈S := AffineSubspace.self_mem_mk' ..
  have dir : S.direction=f.ker := AffineSubspace.direction_mk' ..
  refine ⟨S,⟨p,hp⟩,?_,?_⟩
  · rw [dir]
    have rank := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top] at rank
    simpa [Nat.add_comm] using rank
  · ext x
    have h := AffineSubspace.vsub_right_mem_direction_iff_mem hp x
    change x-p∈S.direction ↔ x∈S at h
    rw [dir,LinearMap.mem_ker,map_sub,sub_eq_zero] at h
    simpa [fibre] using h

theorem reverse_face {d r : ℕ} (S : AffineSubspace (ZMod 2) (Cube d)) (hn : (S : Set (Cube d)).Nonempty)
    (rank : finrank (ZMod 2) S.direction+r=d) :
    ∃ f : Hom d r,Function.Surjective f ∧ ∃ y : Cube r,(↑(fibre f y) : Set (Cube d))=S := by
  obtain ⟨p,hp⟩ := hn
  let W := S.direction
  let e : (Cube d ⧸ W) ≃ₗ[ZMod 2] Cube r := LinearEquiv.ofFinrankEq _ _ (by
    have h : finrank (ZMod 2) (Cube d ⧸ W)+finrank (ZMod 2) W=d := by simpa using W.finrank_quotient_add_finrank
    rw [finrank_fin_fun]
    dsimp [W] at h ⊢
    omega)
  let f := e.toLinearMap.comp W.mkQ
  refine ⟨f,e.surjective.comp W.mkQ_surjective,f p,?_⟩
  ext x
  have h := AffineSubspace.vsub_right_mem_direction_iff_mem hp x
  change x-p∈W ↔ x∈S at h
  rw [←Submodule.ker_mkQ W,LinearMap.mem_ker,map_sub,sub_eq_zero] at h
  simp only [fibre,mem_coe,mem_filter,mem_univ,true_and]
  exact e.injective.eq_iff.trans h

theorem geometric_iff {d r : ℕ} (s : Finset (Cube d)) : s∈flatFamily d r ↔
    ∃ S : AffineSubspace (ZMod 2) (Cube d),(S : Set (Cube d)).Nonempty ∧
    finrank (ZMod 2) S.direction+r=d ∧ (↑s : Set (Cube d))=S := by
  rw [mem_family]
  constructor
  · rintro ⟨f,onto,y,rfl⟩
    exact forward_face f onto y
  · rintro ⟨S,hn,rank,eq⟩
    obtain ⟨f,onto,y,a⟩ := reverse_face S hn rank
    exact ⟨f,onto,y,Finset.coe_injective (a.trans eq.symm)⟩

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.mem_family
#print axioms Green51FlatMultiplicityLaw.family_size
#print axioms Green51FlatMultiplicityLaw.forward_face
#print axioms Green51FlatMultiplicityLaw.reverse_face
#print axioms Green51FlatMultiplicityLaw.geometric_iff
