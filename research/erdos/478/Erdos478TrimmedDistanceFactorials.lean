import Erdos478PrimePowerPivotRows

/-! On either side of an integer pivot, the distances are distinct and
belong to {1,...,N}. Their prime exponents sum to at most the exponent in N!. -/
namespace Erdos478.TrimmedSchur
open Finset

theorem range_mass (q N : ℕ) : ∑ j∈range N,(j+1).factorization q=N.factorial.factorization q := by
  rw [←prod_range_add_one_eq_factorial N,Nat.factorization_prod (fun _ _ ↦ Nat.succ_ne_zero _)]
  simp only [Finsupp.finsetSum_apply]

theorem slots_bound (q N : ℕ) (S : Finset ℕ) (g : ℕ → ℕ)
    (bounds : ∀ i∈S,1≤g i ∧ g i≤N) (inj : Set.InjOn g (S:Set ℕ)) :
    ∑ i∈S,(g i).factorization q≤N.factorial.factorization q := by
  classical
  let f := fun i ↦ g i-1
  have on : Set.InjOn f (S:Set ℕ) := by
    intro a ha b hb eq
    apply inj ha hb
    have := (bounds a ha).1
    have := (bounds b hb).1
    dsimp [f] at eq
    omega
  have sub : S.image f⊆range N := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := bounds i hi
    change f i∈range N
    rw [mem_range]
    dsimp [f]
    omega
  calc
    _ = ∑ i∈S,((f i)+1).factorization q := sum_congr rfl fun i hi ↦ by
      rw [show f i+1=g i by have := (bounds i hi).1;dsimp [f];omega]
    _ = ∑ j∈S.image f,(j+1).factorization q := (sum_image (f:=fun j : ℕ ↦ (j+1).factorization q) on).symm
    _ ≤ ∑ j∈range N,(j+1).factorization q := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ ↦ Nat.zero_le _
    _ = _ := range_mass q N

theorem distances_bound (q N a : ℕ) (ha : a<N) (S : Finset ℕ)
    (sub : S⊆range N) (miss : a∉S) :
    ∑ i∈S,ord q ((i:ℤ)-a)≤2*(N.factorial.factorization q) := by
  classical
  let left : Finset ℕ := S.filter (fun i ↦ i < a)
  let right : Finset ℕ := S.filter (fun i ↦ ¬i < a)
  have l (i : ℕ) (hi : i∈left) : i < a := (mem_filter.mp hi).2
  have r (i : ℕ) (hi : i∈right) : a < i ∧ i < N := by
    obtain ⟨hs,he⟩ := mem_filter.mp hi
    exact ⟨lt_of_le_of_ne (Nat.le_of_not_gt he) (fun eq ↦ miss (eq ▸ hs)),mem_range.mp (sub hs)⟩
  have lb := slots_bound q N left (fun i ↦ a-i)
    (fun i hi ↦ by have := l i hi;omega) (fun i hi j hj eq ↦ by have := l i hi;have := l j hj;dsimp at eq;omega)
  have rb := slots_bound q N right (fun i ↦ i-a)
    (fun i hi ↦ by have := r i hi;omega) (fun i hi j hj eq ↦ by have := r i hi;have := r j hj;dsimp at eq;omega)
  have el : ∑ i∈left,ord q ((i:ℤ)-a)=∑ i∈left,(a-i).factorization q :=
    sum_congr rfl fun i hi ↦ by rw [ord,Int.natAbs_natCast_sub_natCast_of_le (l i hi).le]
  have er : ∑ i∈right,ord q ((i:ℤ)-a)=∑ i∈right,(i-a).factorization q :=
    sum_congr rfl fun i hi ↦ by rw [ord,Int.natAbs_natCast_sub_natCast_of_ge (r i hi).1.le]
  have eq := sum_filter_add_sum_filter_not S (fun i ↦ i < a) (fun i ↦ ord q ((i:ℤ)-a))
  change (∑ i∈left,_) + (∑ i∈right,_)=_ at eq
  omega

end Erdos478.TrimmedSchur

#print axioms Erdos478.TrimmedSchur.range_mass
#print axioms Erdos478.TrimmedSchur.slots_bound
#print axioms Erdos478.TrimmedSchur.distances_bound
