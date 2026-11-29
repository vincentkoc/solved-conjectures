import Erdos722RootedCompanionConfigurations

/-! Every block of the seventeen-point pattern is an affine image of one root block
under an automorphism of the pattern. -/
namespace Erdos722.FivePointSharing
open Finset FiveIntersectionSpectrum
noncomputable section

def multiplier : Fin 4 → Fin 17 := ![1,9,4,2]

private theorem mul_inj : ∀ c, Function.Injective (fun x : Fin 17 => multiplier c*x) := by
  change ∀ c (x y : Fin 17),multiplier c*x=multiplier c*y → x=y
  decide +kernel

def dilate (c : Fin 4) : Equiv.Perm (Fin 17) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (mul_inj c))
def shift (t : Fin 17) := Equiv.addRight t

private def starter (c : Fin 4) := rootBlock.map (dilate c).toEmbedding

set_option maxRecDepth 18000 in
private theorem development :
    pattern = univ.biUnion fun c : Fin 4 => univ.image fun t : Fin 17 =>
      (starter c).map (shift t).toEmbedding := by decide +kernel

set_option maxRecDepth 18000 in
private theorem scale_preserves : ∀ c,pattern.map (dilate c).finsetCongr.toEmbedding=pattern := by decide +kernel

private theorem shift_preserves (t : Fin 17) : pattern.map (shift t).finsetCongr.toEmbedding=pattern := by
  apply eq_of_subset_of_card_le _ (by simp)
  intro C hC
  obtain ⟨B,hB,rfl⟩ := mem_map.mp hC
  rw [development] at hB ⊢
  obtain ⟨c,_,hc⟩ := mem_biUnion.mp hB
  obtain ⟨a,_,rfl⟩ := mem_image.mp hc
  refine mem_biUnion.mpr ⟨c,mem_univ _,mem_image.mpr ⟨a+t,mem_univ _,?_⟩⟩
  change (starter c).map _=((starter c).map _).map _
  rw [map_map]
  congr 1
  apply Function.Embedding.ext
  intro x
  exact (add_assoc x a t).symm

theorem map_after (D : Finset (Finset (Fin 17))) (g h : Equiv.Perm (Fin 17)) :
    D.map (g.trans h).finsetCongr.toEmbedding =
      (D.map g.finsetCongr.toEmbedding).map h.finsetCongr.toEmbedding := by
  rw [map_map]
  congr 1
  apply Function.Embedding.ext
  intro B
  change B.map (g.trans h).toEmbedding=(B.map g.toEmbedding).map h.toEmbedding
  rw [map_map]
  rfl

theorem affine_transitivity {B : Finset (Fin 17)} (mem : B∈pattern) :
    ∃ c t, let s := (dilate c).trans (shift t)
      rootBlock.map s.toEmbedding=B ∧ pattern.map s.finsetCongr.toEmbedding=pattern := by
  rw [development] at mem
  obtain ⟨c,_,hc⟩ := mem_biUnion.mp mem
  obtain ⟨t,_,rfl⟩ := mem_image.mp hc
  refine ⟨c,t,?_,?_⟩
  · unfold starter
    rw [map_map]
    rfl
  · rw [map_after,scale_preserves,shift_preserves]

#print axioms affine_transitivity
end
end Erdos722.FivePointSharing
