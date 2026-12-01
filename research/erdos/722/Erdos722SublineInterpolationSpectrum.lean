import Erdos722NextSublinePointImages
import Erdos722UnassignedSublineCoordinates

/-! Distribution over the unassigned points of an actual prescribed
Steiner embedding, after two pencil tests and a framed partial assignment. -/
namespace Erdos722.SublineInterpolation
open Finset Matrix OnePoint SublineEmbeddings SublinePencils
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
variable (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
variable (ef : Nat.card E=Nat.card F) (gh : Nat.card G=Nat.card H) {t s : OnePoint K} (ts : t≠s)
variable (a : GL (Fin 2) K) (b : GL (Fin 2) L) (A : Set K) (f : K →+* L)

noncomputable def freshWithOptions (t s : OnePoint K) (e : ℕ) : Finset K :=
  univ.filter fun x ↦ x∉usedCoordinates A ∧ (possiblePoints E G F H a b A f x t s).card=e

include ep gp ec gc ef gh ts in
theorem fresh_options_eq_degrees (e : ℕ) : freshWithOptions E G F H a b A f t s e=
    unusedOfDegree A e := by
  ext x
  simp only [freshWithOptions,unusedOfDegree,mem_filter,mem_univ,true_and,point_options_card E G F H ep gp ec gc ef gh ts]

include ep gp ec gc ef gh ts in
theorem fresh_options_histogram {e : ℕ} (he : e≠1) (dv : e∣Module.finrank (Subfield.closure A) K) :
    ((freshWithOptions E G F H a b A f t s e).card : ℤ)=
      ∑ u ∈ e.divisorsAntidiagonal,ArithmeticFunction.moebius u.1*(Nat.card (Subfield.closure A) : ℤ)^u.2 := by
  rw [fresh_options_eq_degrees E G F H ep gp ec gc ef gh ts,
    unassigned_nontrivial A he,degree_histogram A dv]

include ep gp ec gc ef gh ts in
theorem fresh_rigid_options : (freshWithOptions E G F H a b A f t s 1).card=
    Nat.card (Subfield.closure A)-(usedCoordinates A).card := by
  rw [fresh_options_eq_degrees E G F H ep gp ec gc ef gh ts,unassigned_rigid_count]

include ep gp ec gc ef gh ts in
theorem fresh_impossible_option_count {e : ℕ} (dv : ¬e∣Module.finrank (Subfield.closure A) K) :
    freshWithOptions E G F H a b A f t s e=∅ := by
  have he : e≠1 := fun eq ↦ dv (eq ▸ one_dvd _)
  rw [fresh_options_eq_degrees E G F H ep gp ec gc ef gh ts,
    unassigned_nontrivial A he,degree_histogram_outside A dv]

include ep gp ec gc ef gh ts in
theorem fresh_completion_product (x : K) (w : OnePoint L) (hw : w∈possiblePoints E G F H a b A f x t s) :
    (possiblePoints E G F H a b A f x t s).card*
      Nat.card {u : solutions E G F H t s a b A f // u.val (a • (↑x : OnePoint K))=w}=
        Module.finrank (Subfield.closure A) K := by
  rw [point_options_card E G F H ep gp ec gc ef gh ts,
    possible_point_completions E G F H ep gp ec gc ef gh ts a b A f x w hw,degree_step]

#print axioms freshWithOptions
#print axioms fresh_options_eq_degrees
#print axioms fresh_options_histogram
#print axioms fresh_rigid_options
#print axioms fresh_impossible_option_count
#print axioms fresh_completion_product
end Erdos722.SublineInterpolation
