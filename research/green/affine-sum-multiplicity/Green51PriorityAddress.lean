import Mathlib

/-! # Stability of a maximum-priority address under changes to other rows -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51PriorityAddress

variable {I V : Type*} [Fintype I] [Nonempty I] [LinearOrder I] [LinearOrder V]

noncomputable def leaders (s : I→V) : Finset I := univ.filter (fun i => ∀ j,s j ≤ s i)

theorem live (s : I→V) : (leaders s).Nonempty := by
  obtain ⟨i,_,maximal⟩ := exists_max_image univ s (univ_nonempty : (univ : Finset I).Nonempty)
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,fun j => maximal j (mem_univ _)⟩⟩

noncomputable def read (s : I→V) : I := (leaders s).min' (live s)

theorem maximal (s : I→V) (j : I) : s j ≤ s (read s) :=
  (mem_filter.mp (min'_mem _ (live s))).2 j

theorem first (s : I→V) (j : I) (eq : s j = s (read s)) : read s ≤ j :=
  min'_le _ _ (mem_filter.mpr ⟨mem_univ _,fun i => (maximal s i).trans_eq eq.symm⟩)

theorem stable {s t : I→V} (hs : s (read s)=t (read s)) (ht : s (read t)=t (read t)) :
    read s=read t := by
  have eq : s (read t)=s (read s) := le_antisymm (maximal s _) (hs.trans_le ((maximal t _).trans_eq ht.symm))
  exact le_antisymm (first s _ eq) (first t _ (hs.symm.trans (eq.symm.trans ht)))

end Green51PriorityAddress

#print axioms Green51PriorityAddress.leaders
#print axioms Green51PriorityAddress.live
#print axioms Green51PriorityAddress.read
#print axioms Green51PriorityAddress.maximal
#print axioms Green51PriorityAddress.first
#print axioms Green51PriorityAddress.stable
