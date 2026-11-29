import Erdos722BarycentricBinarySupports

/-! # Reading a binary point-pair character on one actual transversal block -/
namespace Erdos722.IndexTwoMotions
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions EditSpectrum
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def coordinate (j : Fin 4) : Word →+ Fibre :=
  Fin.lastCases totalHom (fun k => { toFun := fun v => v k, map_zero' := rfl, map_add' := fun _ _ => rfl }) j

theorem coordinate_full {t : Assignment} (zero : ∑ j,t j=0) (j : Fin 4) :
    coordinate j (inputs t)=t j := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change t 0+t 1+t 2=t 3
    rw [Fin.sum_univ_four] at zero
    exact (show ∀ a b : Fibre,a+b=0 → a=b by decide +kernel) _ _ zero
  · simp [coordinate,inputs]

theorem block_coordinates (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (B : Block d)
    (v : Datum d) (j : Fin 4) : coordinate j (restriction B v)=evalAt (siteOrder d B j).val v := by
  rw [←read_field g B v,coordinate_full (read_sum_zero ((field_range g u hd _).mpr ⟨v,rfl⟩) B)]
  exact (g _).symm_apply_apply _

theorem block_pair_outside (hd : 3≤d) (x y : Cube d) : ∃ B : Block d,
    x∈B.val ∧ y∈B.val ∧ ∃ o : Cube d,o∉B.val := by
  have large : 8≤(univ : Finset (Cube d)).card := by
    simpa [Cube] using Nat.pow_le_pow_right (by decide : 0<2) hd
  have two : ({x,y} : Finset (Cube d)).card≤3 := (card_insert_le ..).trans (by simp)
  obtain ⟨T,pair,_,size⟩ := exists_subsuperset_card_eq (subset_univ ({x,y} : Finset (Cube d))) two (by omega)
  obtain ⟨B,⟨hb,hT⟩,_⟩ := (cubeRule d).isBlockDesign.2 T size
  refine ⟨⟨B,hb⟩,hT (pair (by simp)),hT (pair (by simp)),?_⟩
  by_contra! all
  have eq : B=univ := eq_univ_of_forall all
  have four := (((cubeRule d).mem_blocks B).mp hb).1
  rw [eq] at four
  omega

theorem coordinate_line (c w : Fibre) (cw : dot c w=0) (i : Fin 3) (j : Fin 4) :
    dot c (coordinate j (Pi.single i w))=0 := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change dot c (total (Pi.single i w))=0
    rwa [total_single]
  · by_cases h : k=i
    · subst k; simpa [coordinate] using cw
    · simp [coordinate,Pi.single,Function.update_of_ne h,dot]

def pairCharacter (c : Fibre) (j k : Fin 4) (extra : Bool) : Word →+ ZMod 2 :=
  (dotHom c).comp (coordinate j + if extra then coordinate k else 0)

theorem pair_character_line (c w : Fibre) (cw : dot c w=0) (j k : Fin 4) (extra : Bool) (i : Fin 3) :
    pairCharacter c j k extra (Pi.single i w)=0 := by
  cases extra <;> simp only [pairCharacter,Bool.false_eq_true,↓reduceIte,add_zero,AddMonoidHom.comp_apply,
    AddMonoidHom.add_apply,map_add] <;>
      simp only [show ∀ a : Fibre,dotHom c a=dot c a from fun _ => rfl,coordinate_line c w cw,add_zero]

#print axioms coordinate_full
#print axioms block_coordinates
#print axioms block_pair_outside
#print axioms pair_character_line
end
end Erdos722.IndexTwoMotions
