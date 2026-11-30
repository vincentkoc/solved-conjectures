import Green51MultiplicityWordFibres
import Green51PermutationHitRate

/-! # Exact one-coordinate occupancy probability -/

open scoped Pointwise

open Finset Real Green51OccupancyTypes Green51ExactTilingMenus
namespace Green51TypedCoordinateMenus
open scoped Classical
variable {d : ℕ}

def factorial_product (m : Fin (d+1) → ℕ) := ∏ j,(j.val.factorial)^m j

theorem histogram_words (I X : Type*) [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
    (m : Fin (d+1) → ℕ) (total : (∑ j,m j)=Fintype.card X) (weight : (∑ j,m j*j.val)=Fintype.card I) :
    (good_words I X m).card*factorial_product m=Nat.multinomial univ m*(Fintype.card I).factorial := by
  unfold good_words
  rw [card_biUnion (fun w _ z _ neq => words_disjoint I X neq),sum_mul]
  calc
    _ = ∑ _w∈words X m,(Fintype.card I).factorial := by
      apply sum_congr rfl
      intro w hw
      have model : Green51OccupancyTypes.multiplicity w=m := (mem_filter.mp hw).2
      have eq := factorial_count (X:=I) (fun x => (w x).val) ((word_size_sum X w model).trans weight)
      rw [word_size_product X w model (fun j => j.val.factorial)] at eq
      exact eq
    _ = _ := by simp [word_multinomial m total]

noncomputable def draw_rate (m : Fin (d+1) → ℕ) (b : ℕ) : ℝ :=
  (Nat.multinomial univ m:ℝ)*hit_rate b/factorial_product m

theorem probability_eq (X : Type*) [Fintype X] [DecidableEq X] {b : ℕ} (sz : Fintype.card X=b) (bp : 0<b)
    (m : Fin (d+1) → ℕ) (total : (∑ j,m j)=b) (weight : (∑ j,m j*j.val)=b) :
    ((good_words (Fin b) X m).card:ℝ)/(b:ℝ)^b=draw_rate m b := by
  have eq := histogram_words (Fin b) X m (sz ▸ total) (by simpa using weight)
  rw [Fintype.card_fin] at eq
  have rc : ((good_words (Fin b) X m).card:ℝ)*factorial_product m=(Nat.multinomial univ m:ℝ)*b.factorial := by exact_mod_cast eq
  have fp : (factorial_product m:ℝ)≠0 := by
    have pos : 0<factorial_product m := Finset.prod_pos (fun j _ => pow_pos (Nat.factorial_pos _) _)
    positivity
  unfold draw_rate hit_rate
  have bc : (b:ℝ)≠0 := by positivity
  field_simp
  linear_combination rc

end Green51TypedCoordinateMenus

#print axioms Green51TypedCoordinateMenus.factorial_product
#print axioms Green51TypedCoordinateMenus.histogram_words
#print axioms Green51TypedCoordinateMenus.draw_rate
#print axioms Green51TypedCoordinateMenus.probability_eq
