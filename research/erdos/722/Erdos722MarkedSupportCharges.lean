import Erdos722MarkedDirectionEvents

/-! Sum marked-event charges at source and target points separately. -/
namespace Erdos722.CriticalOrbitPacking
open Finset Equiv
open scoped Classical
noncomputable section
variable {X I : Type*} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]

def pointLoad (w : I → ℝ) (F : I → Finset X) (x : X) : ℝ :=
  ∑ j∈univ.filter (fun j => x∈F j), w j

omit [Fintype I] in
private theorem union_load (s t : Finset I) (w : I → ℝ) (nn : ∀ j,0≤w j) :
    ∑ j∈s∪t,w j ≤ (∑ j∈s,w j)+∑ j∈t,w j := by
  have eq := sum_union_inter (s₁:=s) (s₂:=t) (f:=w)
  have low := sum_nonneg (s:=s∩t) (fun j _ => nn j)
  linarith

omit [Fintype X] in
private theorem supported_load (w : I → ℝ) (nn : ∀ j,0≤w j) (A : Finset X) (F : I → Finset X) :
    ∑ j∈A.biUnion (fun x => univ.filter (fun j => x∈F j)),w j ≤ ∑ x∈A,pointLoad w F x := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A fresh ih =>
    rw [biUnion_insert,sum_insert fresh,pointLoad]
    exact (union_load _ _ w nn).trans (add_le_add le_rfl ih)

theorem avoid_of_point_loads (P Q : I → Mark X) (same : ∀ i,profile (P i)=profile (Q i))
    (K : ℕ) (C : ℝ) (sizeP : ∀ i,(support (P i)).card≤K) (sizeQ : ∀ i,(support (Q i)).card≤K)
    (small : ∀ i,2*cost (P i)<1)
    (src : ∀ x,pointLoad (fun i => cost (P i)) (fun i => support (P i)) x≤C)
    (dst : ∀ x,pointLoad (fun i => cost (P i)) (fun i => support (Q i)) x≤C)
    (nn : 0≤C) (budget : 8*K*C≤1) : ∃ g : Perm X,∀ i,mapped g (P i)≠Q i := by
  apply exists_avoiding_marks P Q same small
  intro i
  let S := fun j => support (P j)
  let T := fun j => support (Q j)
  let w := fun j => cost (P j)
  have pos (j : I) : 0≤w j := by dsimp [w,cost];positivity
  let cover := fun (A : Finset X) (F : I → Finset X) => A.biUnion fun x => univ.filter (fun j => x∈F j)
  have one (A : Finset X) (F : I → Finset X) (sz : A.card≤K) (h : ∀ x,pointLoad w F x≤C) :
      ∑ j∈cover A F,w j ≤ K*C := by
    apply (supported_load w pos A F).trans
    exact (sum_le_sum (fun x (_ : x∈A) => h x)).trans (by
      simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast sz : (A.card:ℝ)≤K) nn)
  have sub : near P Q i ⊆ cover (S i) S ∪ cover (T i) T := by
    intro j hj
    rcases (mem_filter.mp hj).2 with h|h
    · obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp h
      exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hy⟩⟩)
    · obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp h
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hy⟩⟩)
  have less := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => pos j)
  have both := (union_load (cover (S i) S) (cover (T i) T) w pos).trans
    (add_le_add (one _ _ (sizeP i) src) (one _ _ (sizeQ i) dst))
  change (∑ j∈near P Q i,2*w j)≤1/2
  rw [←mul_sum]
  linarith only [less,both,budget]

#print axioms pointLoad
#print axioms avoid_of_point_loads
end
end Erdos722.CriticalOrbitPacking
