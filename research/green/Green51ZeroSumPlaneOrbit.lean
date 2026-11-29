import Green51FifteenAffineOrbits
import Green51AffineColumnRelations
import Green51ZeroSumPlaneCount

/-! # All four-point zero sums form one affine orbit -/

open Finset Green50Downsets Green50Sharp Green51SimplexSection Green51PerfectColumns
open Green51SixteenOrbits
open scoped Classical
namespace Green51Saturation
local notation "F" => ZMod 2
local notation "V" => Cube 11

private theorem quad_ker (a : Fin 4 ↪ V) (total : syndrome (univ.map a)=0) (z : Cube 4) :
    z∈(augmented a).ker ↔ (supp z).card=0 ∨ (supp z).card=4 := by
  have calc' : augmented a z=∑i∈supp z,((1:F),a i) := by
    simp only [augmented,Fintype.linearCombination_apply,supp,sum_filter]
    apply sum_congr rfl;intro i _
    rcases (show ∀u:F,u=0 ∨ u=1 from by decide) (z i) with h|h <;> simp [h]
  change augmented a z=0 ↔ _
  rw [calc']
  have sum : (∑i∈supp z,a i)=syndrome ((supp z).map a) := by simp [syndrome]
  have cap : (supp z).card≤4 := (supp z).card_le_univ.trans_eq (by simp)
  constructor
  · intro zero
    have ev : 2∣(supp z).card := by
      simpa only [Prod.fst_sum,Prod.fst_zero,sum_const,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff]
        using congrArg Prod.fst zero
    have sv : syndrome ((supp z).map a)=0 := by
      simpa only [Prod.snd_sum,Prod.snd_zero,sum] using congrArg Prod.snd zero
    have neq : (supp z).card≠2 := fun h => sum_ne_two _ ((card_map ..).trans h) sv
    omega
  · rintro (empty|full)
    · rw [card_eq_zero.mp empty,sum_empty]
    · have all : supp z=univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using full.ge)
      rw [all];apply Prod.ext
      · simp only [Prod.fst_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Prod.fst_zero];decide
      · simpa [Prod.snd_sum,syndrome] using total

private theorem indexed {A : Finset V} (size : A.card=4) :
    ∃ a : Fin 4 ↪ V,univ.map a=A := by
  let e : A ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using size)
  let a : Fin 4 ↪ V := ⟨fun i => (e.symm i).val,Subtype.val_injective.comp e.symm.injective⟩
  refine ⟨a,?_⟩
  ext x;constructor
  · intro h;obtain ⟨i,_,rfl⟩ := mem_map.mp h;exact (e.symm i).property
  · intro h;exact mem_map.mpr ⟨e ⟨x,h⟩,mem_univ _,congrArg Subtype.val (e.symm_apply_apply _)⟩

theorem planes_one_orbit {A B : Finset V} (ac : A.card=4) (bc : B.card=4)
    (az : syndrome A=0) (bz : syndrome B=0) : AffineCopy A B := by
  obtain ⟨a,rfl⟩ := indexed ac
  obtain ⟨b,rfl⟩ := indexed bc
  have ker : (augmented a).ker=(augmented b).ker := by
    ext z;exact (quad_ker a az z).trans (quad_ker b bz z).symm
  obtain ⟨g,t,h⟩ := affine_of_relations 0 a b ker
  refine ⟨g,t,?_⟩
  ext y;constructor
  · intro hy;obtain ⟨x,hx,rfl⟩ := mem_image.mp hy;obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨i,mem_univ _,(h i).symm⟩
  · intro hy;obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    exact mem_image.mpr ⟨a i,mem_map.mpr ⟨i,mem_univ _,rfl⟩,h i⟩

end Green51Saturation
#print axioms Green51Saturation.planes_one_orbit
