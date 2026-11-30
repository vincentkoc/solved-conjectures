import Green51VotedTupleVariance
import Green51PhysicalSampleMeasures

/-! # The finite hidden-plane experiment in the actual sumset -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Finset Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats
open scoped Classical Pointwise

theorem space_size (n : ℕ) : Fintype.card (Cube (n+2))=4*2^n := by
  simp [Cube,Fintype.card_fun,ZMod.card,pow_add];ring

theorem survivor_size {n : ℕ} (A : Finset (Cube (n+2))) (i : ↥(surviving A)) : i.val.card=2*2^n := by
  obtain ⟨f,hf,y,eqn⟩ := mem_family.mp (mem_filter.mp i.property).1
  rw [←eqn,onto_size f hf,show n+2-1=n+1 by omega,pow_succ,Nat.mul_comm]

theorem physical_mixture {n : ℕ} (h : ℕ) (A : Finset (Cube (n+2))) (pos : 0< contained 1 A) :
    (∑ a : Fin h → Cube (n+2),mixture (fun i : ↥(surviving A) => i.val) a)=1 ∧
    distance h A=(∑ a : Fin h → Cube (n+2),|mixture (fun i : ↥(surviving A) => i.val) a-
      1/(Fintype.card (Fin h → Cube (n+2)):ℝ)|)/2 := by
  have num : Fintype.card ↥(surviving A)=contained 1 A := Fintype.card_coe ..
  letI : Nonempty ↥(surviving A) := Fintype.card_pos_iff.mp (num ▸ pos)
  have size : Fintype.card (Cube (n+2))=2*(2*2^n) := by rw [space_size];ring
  exact ⟨normalized_mass h (2*2^n) _ (survivor_size A) size,
    variation_formula h (2*2^n) _ (survivor_size A) size⟩

theorem physical_chi_square {n : ℕ} (h : ℕ) (A : Finset (Cube (n+2))) (pos : 0< contained 1 A)
    {w : Cube (n+2)} (hw : w∉A+A) :
    squareError (fun a : Fin h → Cube (n+2) => likelihood (fun i : ↥(surviving A) => i.val) a)=
      ((2:ℝ)^h-1)/(contained 1 A:ℝ) := by
  have num : Fintype.card ↥(surviving A)=contained 1 A := Fintype.card_coe ..
  letI : Nonempty ↥(surviving A) := Fintype.card_pos_iff.mp (num ▸ pos)
  have c (i j : ↥(surviving A)) (ne : i≠j) : (i.val∩j.val).card=2^n :=
    common_missing_intersection (mem_filter.mp i.property).1 (mem_filter.mp j.property).1 (fun e => ne (Subtype.ext e))
      (fun h => hw ((mem_filter.mp i.property).2 h)) (fun h => hw ((mem_filter.mp j.property).2 h))
  have e := exact_square h (2^n) _ (survivor_size A) (space_size n) c
  convert e using 1 <;> first | rw [Fintype.card_coe];rfl | rfl

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.space_size
#print axioms Green51HiddenFlatSampling.survivor_size
#print axioms Green51HiddenFlatSampling.physical_mixture
#print axioms Green51HiddenFlatSampling.physical_chi_square
