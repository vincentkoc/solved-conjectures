import Green53ColumnRowRepresentatives
import Green53WalshFrameProjections

/-! # Coefficients for a selected family of distinct parity readings -/

open scoped Pointwise

namespace Green53ExceptionalColumns
open Finset Green53WalshSyndromeCounts Green53SparseFrameReadings
open scoped Classical
variable {J A : Type*}

noncomputable def coefficient (S : Finset J) (f : J → A) (u:J → ℝ) (r:A) :=
  ∑ j∈S.filter (fun j => f j=r),u j

theorem coefficient_bound (S : Finset J) (f : J → A) (u:J → ℝ) (r:A)
    (inj : Set.InjOn f S) (bd : ∀ j∈S, |u j|≤1) : |coefficient S f u r|≤1 := by
  classical
  by_cases e : ∃ j∈S,f j=r
  · obtain ⟨j,hj,rfl⟩ := e
    have one : S.filter (fun k => f k=f j)={j} := by
      ext k
      constructor
      · intro hk
        exact mem_singleton.mpr (inj (mem_filter.mp hk).1 hj (mem_filter.mp hk).2)
      · intro hk
        obtain rfl := mem_singleton.mp hk
        exact mem_filter.mpr ⟨hj,rfl⟩
    simpa only [coefficient,one,sum_singleton] using bd j hj
  · have empty : S.filter (fun j => f j=r)=∅ := eq_empty_iff_forall_notMem.mpr
      fun j hj => e ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
    simp [coefficient,empty]

theorem sum_projection (S : Finset J) (B : Finset A) (f:J → A) (u:J → ℝ) (v:A → ℝ)
    (hit : ∀ j∈S,f j∈B) :
    ∑ r∈B,coefficient S f u r*v r = ∑ j∈S,u j*v (f j) := by
  classical
  unfold coefficient
  simp_rw [sum_mul]
  calc
    _ = ∑ r∈B,∑ j∈S.filter (fun j => f j=r),u j*v (f j) := by
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro j hj
      rw [(mem_filter.mp hj).2]
    _ = _ := sum_fiberwise_of_maps_to hit _
end Green53ExceptionalColumns

#print axioms Green53ExceptionalColumns.coefficient
#print axioms Green53ExceptionalColumns.coefficient_bound
#print axioms Green53ExceptionalColumns.sum_projection
