import Green53BalancedColumnProducts

/-! # Extending central words on the free coordinates -/

open scoped Pointwise

namespace Green53AlignedBallPatterns
open Finset Green53Threshold
open scoped Classical
variable {J : Type*} [Fintype J] {m : ℕ}

theorem fill_slab (T : Finset J) (c : Fin m → J → F) (x : J → F)
    (free : (fun j : {j // j∉T} => x j.val) ∈ slab (fun i j => c i j.val) m) :
    x ∈ slab c (m+T.card) := by
  classical
  apply mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i
  have small := (mem_filter.mp free).2 i
  let v (j : J) := spin (c i j)*spin (x j)
  have split := Fintype.sum_subtype_add_sum_subtype (fun j => j∈T) v
  have cap (j : T) : |v j.val| ≤ 1 := by
    by_cases a : c i j.val=0 <;> by_cases b : x j.val=0 <;> norm_num [v,spin,a,b]
  have fixed : |∑ j:T, v j.val| ≤ T.card := by
    calc
      _ ≤ ∑ j:T, |v j.val| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j:T, (1:ℝ) := sum_le_sum fun j _ => cap j
      _ = _ := by simp
  change |∑ j, v j| ≤ ((m+T.card:ℕ):ℝ)
  rw [←split, Nat.cast_add]
  have same : Finset.Subtype.fintype T = Subtype.fintype (fun j : J => j∈T) := Subsingleton.elim _ _
  rw [same] at fixed
  exact (abs_add_le ..).trans ((add_le_add fixed small).trans_eq (add_comm ..))

/-- A single set of pivot coordinates completes every free word at
every attainable syndrome. -/
theorem slice_section {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Q : (J → F) →ₗ[F] V) :
    ∃ T : Finset J, T.card ≤ Module.finrank F V ∧
      ∀ (z : J → F) (u : {j // j∉T} → F),
        ∃ x : J → F, Q x=Q z ∧ ∀ j : {j // j∉T}, x j.val=u j := by
  classical
  obtain ⟨T,_,bound,repair⟩ := Green53ParityThreshold.sparse_correction Q univ
  refine ⟨T,bound,?_⟩
  intro z u
  let w (j : J) : F := if h : j∉T then u ⟨j,h⟩ else 0
  obtain ⟨v,zero,eq⟩ := repair (z-w) (by simp)
  refine ⟨w+v,?_,?_⟩
  · rw [map_add,eq,map_sub]; abel
  · intro j
    simp [w,j.property,zero _ j.property]
end Green53AlignedBallPatterns

#print axioms Green53AlignedBallPatterns.fill_slab
#print axioms Green53AlignedBallPatterns.slice_section
