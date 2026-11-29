import Green51TwoColumnExchange

/-! # Oppositely ordering one row balances accumulated column totals -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51FoldedBalance

theorem opposite_order {I : Type*} [Fintype I] [DecidableEq I] (a b : I → ℕ) :
    ∃ π : Equiv.Perm I, ∀ i j, a j<a i → b (π i)≤b (π j) := by
  classical
  let energy (π : Equiv.Perm I) := ∑ i, (a i+b (π i))^2
  obtain ⟨π,_,best⟩ := exists_min_image (univ : Finset (Equiv.Perm I)) energy ⟨1,mem_univ _⟩
  refine ⟨π,fun i j gt => ?_⟩
  by_contra! bad
  have ne : i≠j := by intro h;subst j;omega
  let σ := (Equiv.swap i j).trans π
  have drop : energy σ<energy π := by
    apply sum_swap _ _ ne
    · intro k ki kj;simp [σ,Equiv.swap_apply_of_ne_of_ne ki kj]
    · simpa [σ,ne] using exchange_quadratic gt bad
  exact (not_lt_of_ge (best σ (mem_univ _))) drop

theorem balanced_step {I : Type*} [Fintype I] [DecidableEq I] (a b : I→ℕ) {L : ℕ}
    (old : ∀ i j, a i≤a j+L) (row : ∀ i j,b i≤b j+L) :
    ∃ π : Equiv.Perm I, ∀ i j,a i+b (π i)≤a j+b (π j)+L := by
  obtain ⟨π,ord⟩ := opposite_order a b
  refine ⟨π,fun i j => ?_⟩
  by_cases hi : a j<a i
  · have := ord i j hi;have := old i j;omega
  · have := row (π i) (π j);omega

theorem balanced_rows {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J] (S : Finset J)
    (a : J → I → ℕ) {L : ℕ} (row : ∀ y∈S,∀ i j, a y i≤a y j+L) :
    ∃ π : J → Equiv.Perm I, ∀ i j, (∑ y∈S,a y (π y i))≤(∑ y∈S,a y (π y j))+L := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simp⟩
  | @insert y S hy ih =>
    obtain ⟨π,old⟩ := ih (fun z hz => row z (mem_insert_of_mem hz))
    obtain ⟨σ,new⟩ := balanced_step (fun i => ∑ z∈S,a z (π z i)) (a y) old (row y (mem_insert_self ..))
    refine ⟨Function.update π y σ,fun i j => ?_⟩
    have keep (i : I) : (∑ z∈S,a z (Function.update π y σ z i))=∑ z∈S,a z (π z i) := by
      apply sum_congr rfl
      intro z hz
      have ne : z≠y := fun eq => hy (eq ▸ hz)
      simp [ne]
    simp only [sum_insert hy,Function.update_self,keep]
    have := new i j
    omega

end Green51FoldedBalance

#print axioms Green51FoldedBalance.opposite_order
#print axioms Green51FoldedBalance.balanced_step
#print axioms Green51FoldedBalance.balanced_rows
