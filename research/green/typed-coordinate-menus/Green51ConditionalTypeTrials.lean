import Green51CoordinateTypeHistograms
import Green51TypedIndependentColumns
import Green51SampleConditioningError

/-! # Uniform fixed-size coordinate trial error -/

open scoped Pointwise

open Finset Real Green51ExactTilingMenus Green51OccupancyTypes
namespace Green51TypedCoordinateMenus
open scoped Classical Pointwise

theorem coordinate_error (X : Type*) [Fintype X] [DecidableEq X] [AddGroup X] {d b L : ℕ}
    (sz : Fintype.card X=b) (m : Fin (d+1) → ℕ) (bp : 0<b) (lp : 0<L) (fit : d≤b^(L-1))
    (total : (∑ j,m j)=b) (weight : (∑ j,m j*j.val)=b) :
    |fraction (coordinate_menu X L) b (proportions m b)-(1-(1-draw_rate m b)^L)|≤
      1-distinct_draw (b^L) b := by
  let C := good_words (Fin b) X m
  let E := selected_arrays C L
  let S := samples (coordinate_menu X L) b (proportions m b)
  have ord : Fintype.card (Fin L → X)=b^L := by simp [sz]
  have room : b≤Fintype.card (Fin L → X) := by rw [ord];exact Nat.le_self_pow lp.ne' b
  have size : ∀ B∈S,B.card=b := by
    intro B h
    obtain ⟨A,_,yes⟩ := mem_samples.mp h
    exact (mem_typed.mp yes).1
  have agree (v : Fin b → Fin L → X) (hi : Function.Injective v) : v∈E ↔ sample_image v∈S := by
    simpa only [E,selected_arrays,mem_filter,mem_univ,true_and] using (coordinate_menu_type X sz m fit v hi).symm
  have h := conditioned_error Fintype.card_pos room S size E agree
  rw [ord] at h
  have arr := independent_fraction Fintype.card_pos C L
  rw [array_fraction,sz,probability_eq X sz bp m total weight] at arr
  have pow : (((b^L:ℕ):ℝ))^b=((b:ℝ)^b)^L := by rw [Nat.cast_pow,←pow_mul,←pow_mul,Nat.mul_comm]
  rw [pow] at h
  rw [←arr,fraction,ord]
  exact h

end Green51TypedCoordinateMenus

#print axioms Green51TypedCoordinateMenus.coordinate_error
