import Green51IndependentCoverCoordinates
import Green51MultiplicityWordCounts

/-! # Independent occupancy events across the coordinates of a random array -/

open scoped Pointwise

open Finset Function Green51ExactTilingMenus
namespace Green51TypedCoordinateMenus
open scoped Classical

noncomputable def selected_arrays {b : ℕ} {X : Type*} [Fintype X] [DecidableEq X] (C : Finset (Fin b → X)) (L : ℕ) :=
  univ.filter fun v : Fin b → Fin L → X => ∃ i,(fun k => v k i)∈C

theorem bad_array_size {b : ℕ} {X : Type*} [Fintype X] [DecidableEq X] (C : Finset (Fin b → X)) (L : ℕ) :
    (Fintype.card X^b-(C.card))^L+(selected_arrays C L).card=(Fintype.card X^b)^L := by
  classical
  let E := transpose_array X b L
  have eq : (univ.filter fun v : Fin b → Fin L → X => ¬∃ i,(fun k => v k i)∈C)=
      (Fintype.piFinset (fun _ : Fin L => univ \ C)).map E.symm.toEmbedding := by
    ext v
    simp only [mem_filter,mem_univ,true_and,not_exists,mem_map]
    constructor
    · intro h
      exact ⟨E v,Fintype.mem_piFinset.mpr (fun i => mem_sdiff.mpr ⟨mem_univ _,h i⟩),E.symm_apply_apply v⟩
    · rintro ⟨w,hw,rfl⟩ i
      exact (mem_sdiff.mp ((Fintype.mem_piFinset.mp hw) i)).2
  have count := card_filter_add_card_filter_not (s:=(univ : Finset (Fin b → Fin L → X))) (p:=fun v => ∃ i,(fun k => v k i)∈C)
  rw [eq,card_map,Fintype.card_piFinset_const,card_sdiff_of_subset (subset_univ C)] at count
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,←pow_mul] at count ⊢
  rw [Nat.mul_comm b L]
  exact (Nat.add_comm _ _).trans count

noncomputable def array_fraction {b : ℕ} {X : Type*} [Fintype X] [DecidableEq X] (C : Finset (Fin b → X)) (L : ℕ) :=
  ((selected_arrays C L).card:ℝ)/((Fintype.card X:ℝ)^b)^L

theorem independent_fraction {b : ℕ} {X : Type*} [Fintype X] [DecidableEq X] (xp : 0<Fintype.card X)
    (C : Finset (Fin b → X)) (L : ℕ) :
    array_fraction C L=1-(1-(C.card:ℝ)/(Fintype.card X:ℝ)^b)^L := by
  have le : C.card≤Fintype.card X^b := by simpa using card_le_univ C
  have eq : ((Fintype.card X:ℝ)^b-C.card)^L+(selected_arrays C L).card=((Fintype.card X:ℝ)^b)^L := by exact_mod_cast bad_array_size C L
  have pos : (0:ℝ)<Fintype.card X := by exact_mod_cast xp
  let V := (Fintype.card X:ℝ)^b
  have vp : 0<V := pow_pos pos _
  change (selected_arrays C L).card/V^L=1-(1-(C.card:ℝ)/V)^L
  rw [show 1-(C.card:ℝ)/V=(V-C.card)/V by field_simp,div_pow]
  apply (div_eq_iff (pow_ne_zero L vp.ne')).mpr
  rw [sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero L vp.ne')]
  change (selected_arrays C L).card=V^L-(V-C.card)^L
  change (V-C.card)^L+(selected_arrays C L).card=V^L at eq
  linarith

end Green51TypedCoordinateMenus

#print axioms Green51TypedCoordinateMenus.selected_arrays
#print axioms Green51TypedCoordinateMenus.bad_array_size
#print axioms Green51TypedCoordinateMenus.array_fraction
#print axioms Green51TypedCoordinateMenus.independent_fraction
