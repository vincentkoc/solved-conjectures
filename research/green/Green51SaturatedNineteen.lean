import Green51FlatSubsets
import Green51DeletionOctads

/-! # A nineteen-point set maximal under affine three-space avoidance -/

open Finset Green50Downsets Green50Sharp Green51SimplexSection Green51TenDimensions
open Green51ShortenedRelations Green51TwentyCodeModels Green51SystematicChecks Green51TwentyLabelCount
open scoped Classical Pointwise
namespace Green51NineteenCompletions
local notation "V" => Cube 12

def seed := (labelSet 1).erase (site 1 6)

theorem seed_size : seed.card=19 := by
  have mem : site 1 6∈labelSet 1 := mem_image_of_mem _ (mem_univ _)
  rw [seed,card_erase_of_mem mem]
  simp [labelSet,card_image_of_injective _ (injective_site _)]

theorem seed_avoids : ¬∃ p,FlatAt seed p := by
  intro flat
  obtain ⟨z,size,sub,many⟩ := relation_of_subset_flat (site 1) (injective_site 1) seed
    (erase_subset _ _) (by rw [seed_size]; decide) (no_linear 1) flat
  obtain ⟨u,rfl⟩ := (code 1).surjective z
  simp only [code_apply,point_weight] at size
  have off : (row 1 u).testBit 6=false := by
    cases flag : (row 1 u).testBit 6
    · rfl
    · have hi : (6 : Fin 20)∈supp ((code 1) u).val := by simp [code_apply,supp,Green51SystematicChecks.point,flag]
      exact ((mem_erase.mp (sub (mem_image_of_mem _ hi))).1 rfl).elim
  have bound : ∀ j : Fin 128, row 1 j<2^20 := by decide +kernel
  rw [Green51RelationTables.table_count (site 1) (code 1)] at many
  simp only [code_apply,support_inclusion (bound _)] at many
  have small : ∀ i : Fin 128, bitCount (row 1 i) 20=16 → (row 1 i).testBit 6=false →
      (univ.filter (fun j : Fin 128 => row 1 j &&& row 1 i=row 1 j)).card<16 := by decide +kernel
  exact (small u size off).not_ge many

theorem seed_octads : (octads seed).card=30 := (erased 1 6).trans (by decide +kernel)

/-- This nineteen-point set avoids affine three-spaces in its double, and
every strict superset contains such a space in its double. -/
theorem saturated : seed.card=19 ∧ (¬∃ p,FlatAt seed p) ∧
    ∀ B : Finset V,seed⊂B → ∃ p,FlatAt B p := by
  refine ⟨seed_size,seed_avoids,?_⟩
  intro B h
  obtain ⟨x,hx,out⟩ := exists_of_ssubset h
  classical
  by_contra! no
  have sub : insert x seed⊆B := insert_subset hx h.subset
  have avoid : ¬∃ p,FlatAt (insert x seed) p := by
    rintro ⟨p,hp⟩
    exact no p (Green51FlatSections.flat_mono sub hp)
  have size : (insert x seed).card=20 := by rw [card_insert_of_notMem out,seed_size]
  have bad := possible seed seed_size ⟨x,out,size,avoid⟩
  rw [seed_octads] at bad
  exact (by decide : 30∉({27,28,29,31,32,33,35,37,45}:Finset ℕ)) bad

end Green51NineteenCompletions
#print axioms Green51NineteenCompletions.saturated