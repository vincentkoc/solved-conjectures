import Erdos722FiveIntersectionSeed

/-! A relabelling fixing any chosen block pointwise and sharing that block alone. -/
namespace Erdos722.FiveIntersectionSpectrum
open Finset SmallOrders

private def starter : Fin 4 → Finset (Fin 17) := ![
  {0,1,2,6,13}, {0,1,3,9,15}, {0,1,4,7,8}, {0,2,4,9,12}]

private def shift (t : Fin 17) := Equiv.addRight t

set_option maxRecDepth 16000 in
private theorem development :
    pattern = univ.biUnion fun i : Fin 4 => univ.image fun t : Fin 17 =>
      (starter i).map (shift t).toEmbedding := by decide +kernel

private theorem invariant (t : Fin 17) : pattern.map (shift t).finsetCongr.toEmbedding=pattern := by
  apply eq_of_subset_of_card_le _ (by simp)
  intro X hX
  obtain ⟨B,hB,rfl⟩ := mem_map.mp hX
  rw [development] at hB ⊢
  obtain ⟨i,_,hB⟩ := mem_biUnion.mp hB
  obtain ⟨s,_,rfl⟩ := mem_image.mp hB
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨s+t,mem_univ _,?_⟩⟩
  change (starter i).map _=((starter i).map _).map _
  rw [map_map]
  congr 1
  apply Function.Embedding.ext
  intro x
  exact (add_assoc x s t).symm

private def rootedLabels : Fin 4 → Fin 17 → Fin 17 := ![
  ![0,1,2,15,9,16,6,5,8,11,3,7,4,13,10,14,12],
  ![0,1,14,3,12,10,11,13,2,9,7,8,16,6,5,15,4],
  ![0,1,15,9,4,12,3,7,8,6,16,13,5,14,10,2,11],
  ![0,11,2,5,4,15,1,8,6,9,7,3,12,13,10,16,14]]

private theorem rooted_injective : ∀ i, Function.Injective (rootedLabels i) := by
  change ∀ i x y, rootedLabels i x=rootedLabels i y → x=y
  decide +kernel

private noncomputable def rooted (i : Fin 4) : Equiv.Perm (Fin 17) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (rooted_injective i))

set_option maxRecDepth 16000 in
private theorem rooted_certificate : ∀ i : Fin 4,
    pattern ∩ pattern.map (rooted i).finsetCongr.toEmbedding={starter i} ∧
    ∀ x : Fin 17, x∈starter i → rooted i x=x := by decide +kernel

private theorem map_twice (D : Finset (Finset (Fin 17))) (a b : Equiv.Perm (Fin 17)) :
    (D.map a.finsetCongr.toEmbedding).map b.finsetCongr.toEmbedding =
      D.map (a.trans b).finsetCongr.toEmbedding := by
  rw [map_map]
  congr 1
  apply Function.Embedding.ext
  intro B
  exact map_map ..

theorem local_pointed {B : Finset (Fin 17)} (hB : B∈pattern) :
    ∃ g : Equiv.Perm (Fin 17), pattern ∩ pattern.map g.finsetCongr.toEmbedding={B} ∧
      ∀ x∈B, g x=x := by
  rw [development] at hB
  obtain ⟨i,_,hB⟩ := mem_biUnion.mp hB
  obtain ⟨s,_,rfl⟩ := mem_image.mp hB
  let u := shift s
  have inv : pattern.map u.symm.finsetCongr.toEmbedding=pattern := by
    have q := congrArg (fun F => F.map u.symm.finsetCongr.toEmbedding) (invariant s)
    change (pattern.map u.finsetCongr.toEmbedding).map u.symm.finsetCongr.toEmbedding=_ at q
    rw [map_twice,Equiv.self_trans_symm] at q
    simpa using q.symm
  refine ⟨(u.symm.trans (rooted i)).trans u,?_,?_⟩
  · have q := congrArg (fun F => F.map u.finsetCongr.toEmbedding) (rooted_certificate i).1
    simp only [map_inter,map_singleton] at q
    rw [show pattern.map u.finsetCongr.toEmbedding=pattern from invariant s] at q
    rw [←map_twice,←map_twice,inv]
    exact q
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    change u (rooted i (u.symm (u y)))=u y
    rw [Equiv.symm_apply_apply,(rooted_certificate i).2 y hy]

#print axioms local_pointed
end Erdos722.FiveIntersectionSpectrum
