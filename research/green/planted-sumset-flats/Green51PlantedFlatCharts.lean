import Green51AugmentedCellCoverage
import Green51SliceCosetIncidence

/-! # Transporting arbitrary additions into complementary coordinates of a target -/

open scoped Pointwise

open Finset Green53BasisHoles Green51UniformSliceFlatLaw Green51RectangularGraphFlats
namespace Green51PlantedSumsetFlats
open scoped Classical Pointwise
local notation "F" => ZMod 2
variable {I L Y : Type*} [Fintype I] [Fintype L] [AddCommGroup L] [DecidableEq L] [Fintype Y] [DecidableEq Y]

def patchable {n : ℕ} (U A : Finset (Cube n)) (u : ℕ) :=
  ∃ R : Finset (Cube n), R.card ≤ u ∧ U ⊆ (A∪R)+(A∪R)

noncomputable def patch_codes {n : ℕ} (c : Y) (U : Finset (Cube n)) (u : ℕ) : Finset (Cube n→Y) :=
  univ.filter fun f => patchable U (marked c f) u

theorem pair_with_additions (c : Y) (f : I→L→Y) (R : Finset (I×L)) (i : I) {x y : L}
    (ne : x≠y) (hx : f i x=c ∨ (i,x)∈R) (hy : f i y=c ∨ (i,y)∈R) :
    x+y ∈ extra_letters c f R ∪ univ.biUnion fun j => cell_sums c (f j) := by
  classical
  have from_left {a b : L} (ha : (i,a)∈R) (hb : f i b=c ∨ (i,b)∈R) : a+b∈extra_letters c f R := by
    apply mem_biUnion.mpr
    refine ⟨(i,a),ha,?_⟩
    rcases hb with h | h
    · exact mem_union_left _ (mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(i,b),h,rfl⟩)
  rcases hx with h | h
  · rcases hy with hy | hy
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,pair_letter ne h hy⟩)
    · exact mem_union_left _ (add_comm y x ▸ from_left hy (Or.inl h))
  · exact mem_union_left _ (from_left h hy)

theorem patched_chart {n : ℕ} (c : Y) (U : Finset (Cube n)) (u : ℕ) (K H : Submodule F (Cube n))
    (e : (K×H)≃ₗ[F] Cube n) (embed : ∀ z : H,e (0,z)=(z:Cube n)) :
    (patch_codes c U u).card ≤ (augmented_cover K c (target_letters H U) u).card := by
  classical
  let E := restrict_cube (Y:=Y) e.toEquiv
  have sub : (patch_codes c U u).map E.toEmbedding ⊆ augmented_cover K c (target_letters H U) u := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_map.mp hg
    obtain ⟨R,card,hit⟩ := (mem_filter.mp hf).2
    let S := R.map e.symm.toEquiv.toEmbedding
    have pushed {x : K×H} (hx : e x∈R) : x∈S := mem_map.mpr ⟨e x,hx,e.symm_apply_apply x⟩
    simp only [augmented_cover,mem_filter,mem_univ,true_and]
    refine ⟨S,by simpa [S] using card,?_⟩
    intro z hz
    obtain ⟨nz,hU⟩ := (mem_filter.mp hz).2
    obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp (hit hU)
    obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective a
    obtain ⟨⟨j,y⟩,rfl⟩ := e.surjective b
    have coords : (i,x)+(j,y)=(0,z) := e.injective (by rw [map_add,eq,embed])
    have hi : i+j=0 := congrArg Prod.fst coords
    have hz : x+y=z := congrArg Prod.snd coords
    have ij : i=j := by calc i=i+(j+j) := by rw [ZModModule.add_self,add_zero]
                             _=(i+j)+j := (add_assoc ..).symm
                             _=j := by rw [hi,zero_add]
    subst j
    have ne : x≠y := by rintro rfl;exact nz (hz.symm.trans (ZModModule.add_self x))
    have same {w : K×H} (h : e w∈marked c f) : f (e w)=c := (mem_filter.mp h).2
    refine hz ▸ pair_with_additions c (E f) S i ne ?_ ?_
    · exact (mem_union.mp ha).imp same pushed
    · exact (mem_union.mp hb).imp same pushed
  simpa only [card_map] using card_le_card sub

end Green51PlantedSumsetFlats

#print axioms Green51PlantedSumsetFlats.patchable
#print axioms Green51PlantedSumsetFlats.patch_codes
#print axioms Green51PlantedSumsetFlats.pair_with_additions
#print axioms Green51PlantedSumsetFlats.patched_chart
