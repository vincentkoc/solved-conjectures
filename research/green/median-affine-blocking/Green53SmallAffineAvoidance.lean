import Green53BinaryBlockingLower

/-! # Missing fibres and affine subspaces of prescribed dimension -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53MedianAffineBlocking
open scoped Classical
local notation "F" => ZMod 2

theorem flat_from_missing {n d : ℕ} {B : Finset (Cube n)} (missing : ¬blocks d B) :
    ∃ S : AffineSubspace F (Cube n), (S:Set (Cube n)).Nonempty ∧
      Module.finrank F S.direction+d=n ∧ ∀ x∈S,x∉B := by
  unfold blocks at missing
  push_neg at missing
  obtain ⟨Q,onto,y,miss⟩ := missing
  obtain ⟨p,rfl⟩ := onto y
  let S := AffineSubspace.mk' p Q.ker
  have hp : p∈S := AffineSubspace.self_mem_mk' ..
  refine ⟨S,⟨p,hp⟩,?_,?_⟩
  · have rank := Q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top] at rank
    rw [show S.direction=Q.ker from AffineSubspace.direction_mk' ..]
    simpa [Nat.add_comm] using rank
  · intro x hx hB
    have dir : x-p∈S.direction := (AffineSubspace.vsub_right_mem_direction_iff_mem hp x).mpr hx
    rw [show S.direction=Q.ker from AffineSubspace.direction_mk' ..] at dir
    exact miss x hB (sub_eq_zero.mp (by rw [←map_sub]; exact LinearMap.mem_ker.mp dir))

theorem meets_flat {n d : ℕ} (len : d≤n) {B : Finset (Cube n)} (hits : blocks d B)
    (S : AffineSubspace F (Cube n)) (nonempty : (S:Set (Cube n)).Nonempty)
    (large : n≤Module.finrank F S.direction+d) : ∃ x∈S,x∈B := by
  classical
  obtain ⟨p,hp⟩ := nonempty
  obtain ⟨f,ind⟩ := exists_linearIndependent_of_le_finrank (R:=F) (M:=S.direction) (show n-d≤Module.finrank F S.direction by omega)
  let g (j : Fin (n-d)) := (f j).val
  have gi : LinearIndependent F g := ind.map' S.direction.subtype (Submodule.ker_subtype _)
  let W := Submodule.span F (Set.range g)
  have sub : W≤S.direction := Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact (f j).property)
  have size : Module.finrank F W=n-d := by simpa [W] using finrank_span_eq_card gi
  let E : (Cube n ⧸ W) ≃ₗ[F] Cube d := LinearEquiv.ofFinrankEq _ _ (by
    have rank : Module.finrank F (Cube n ⧸ W)+Module.finrank F W=n := by simpa using W.finrank_quotient_add_finrank
    have fd : Module.finrank F (Cube d)=d := by simp
    omega)
  let Q := E.toLinearMap.comp W.mkQ
  obtain ⟨x,hx,eqn⟩ := hits Q (E.surjective.comp W.mkQ_surjective) (Q p)
  have eqn' : W.mkQ x=W.mkQ p := E.injective eqn
  have diff : x-p∈W := by
    rw [←Submodule.ker_mkQ W,LinearMap.mem_ker,map_sub,eqn',sub_self]
  exact ⟨x,(AffineSubspace.vsub_right_mem_direction_iff_mem hp x).mp (sub diff),hx⟩

end Green53MedianAffineBlocking

#print axioms Green53MedianAffineBlocking.flat_from_missing
#print axioms Green53MedianAffineBlocking.meets_flat
