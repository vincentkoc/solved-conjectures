import Green16ZhaoEdgeProfiles

/-! # Exact third-difference-moment counts of Zhao sextuples -/

namespace Green16BinaryZhaoMoments

open Finset Green16BinaryDigitCollisions Green16DifferenceFibreCubes Green16ZhaoEdgeProfiles
open scoped Classical

noncomputable section

def solutions {n : ℕ} (b : ℕ) (C : Finset (Word n)) := (cube (edges C)).filter (hits b)
def violations {n : ℕ} (b : ℕ) (C : Finset (Word n)) :=
  (cube (edges C)).filter fun t => hits b t ∧ ¬trivial b t

theorem sector {n b : ℕ} (hb : 7≤b) (C : Finset (Word n)) (d : Fin n → ℤ) :
    ((solutions b C).filter fun t => shift t.1=d)=cube (fibre C d) := by
  ext t
  simp only [solutions,cube,fibre,mem_product,mem_filter,hits_iff hb]
  grind

theorem genuine_sector {n b : ℕ} (hb : 7≤b) (C : Finset (Word n)) (d : Fin n → ℤ) :
    ((violations b C).filter fun t => shift t.1=d)=
      if d=0 then ∅ else (cube (fibre C d)).filter fun t => ¬(t.1=t.2.1 ∧ t.1=t.2.2) := by
  ext t
  by_cases zero : d=0
  · simp only [violations,mem_filter,genuine hb,zero,if_true,Finset.notMem_empty,false_iff]
    tauto
  · simp only [violations,mem_filter,genuine hb,zero,if_false,cube,fibre,mem_product,repeated]
    grind

theorem total {n b : ℕ} (hb : 7≤b) (C : Finset (Word n)) :
    (solutions b C).card=C.card^3+∑ d∈(shifts C).erase 0,(fibre C d).card^3 := by
  have maps : ∀ t∈solutions b C,shift t.1∈insert 0 (shifts C) :=
    fun t ht => mem_insert_of_mem (mem_image_of_mem _ (mem_product.mp (mem_filter.mp ht).1).1)
  rw [card_eq_sum_card_fiberwise maps]
  simp only [sector hb,cube_size]
  rw [←sum_erase_add _ _ (mem_insert_self ..),zero_size]
  simp [add_comm]

theorem nontrivial {n b : ℕ} (hb : 7≤b) (C : Finset (Word n)) :
    (violations b C).card=∑ d∈(shifts C).erase 0,((fibre C d).card^3-(fibre C d).card) := by
  have maps : ∀ t∈violations b C,shift t.1∈(shifts C).erase 0 := by
    intro t ht
    obtain ⟨m,h⟩ := mem_filter.mp ht
    exact mem_erase.mpr ⟨((genuine hb t).mp h).2.1,mem_image_of_mem _ (mem_product.mp m).1⟩
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro d hd
  rw [genuine_sector hb,if_neg (mem_erase.mp hd).1,unequal_edges]

end
end Green16BinaryZhaoMoments

#print axioms Green16BinaryZhaoMoments.total
#print axioms Green16BinaryZhaoMoments.nontrivial
