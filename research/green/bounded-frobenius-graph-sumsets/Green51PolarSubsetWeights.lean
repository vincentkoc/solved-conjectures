import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two

/-! # Cancellation of terms missing a direction in a binary cube difference -/


open Finset Fintype
open scoped Classical BigOperators

namespace Green51ReducedTrace

variable {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq I]

theorem subset_weight [CommRing K] [CharP K 2] (s : Finset I) (v : K) :
    (∑ T : Finset I, if s ⊆ T then v else 0) = if s = univ then v else 0 := by
  classical
  have interval : (univ.filter (fun T : Finset I => s ⊆ T)) = Icc s univ := by
    ext T
    simp [Finset.le_iff_subset]
  rw [←sum_filter,interval,sum_const,nsmul_eq_mul,card_Icc_finset (subset_univ s),Nat.cast_pow,Nat.cast_ofNat]
  by_cases full : s = univ
  · simp [full]
  · have proper : s.card < (univ : Finset I).card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,full⟩)
    rw [if_neg full,CharTwo.two_eq_zero,zero_pow (Nat.sub_ne_zero_of_lt proper),zero_mul]

def choices (T : Finset I) : Finset (Option I) := insert none (T.image some)

noncomputable def used (f : J → Option I) : Finset I :=
  univ.filter (fun i => ∃ j,f j = some i)

theorem choices_used (f : J → Option I) (T : Finset I) :
    (∀ j,f j ∈ choices T) ↔ used f ⊆ T := by
  classical
  constructor
  · intro all i hi
    obtain ⟨j,hj⟩ : ∃ j,f j = some i := (mem_filter.mp hi).2
    simpa [choices,hj] using all j
  · intro incl j
    cases val : f j with
    | none => simp [choices]
    | some i =>
      have inside : i ∈ used f := mem_filter.mpr ⟨mem_univ _,j,val⟩
      simpa [choices] using incl inside

end Green51ReducedTrace

#print axioms Green51ReducedTrace.subset_weight
#print axioms Green51ReducedTrace.choices_used
