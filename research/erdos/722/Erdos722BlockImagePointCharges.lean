import Erdos722LopsidedBlockImages

/-! Charge the dependency neighbourhood of a prescribed image to its free points. -/
namespace Erdos722.SubsystemPacking
open Finset Equiv
noncomputable section
variable {X I : Type*} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]

def pointCharge (E : I → ImageEvent X) (support : I → Finset X) (x : X) : ℝ :=
  ∑ j∈univ.filter (fun j => x ∈ support j),(E j).charge

omit [Fintype I] in
private theorem union_bound (s t : Finset I) (f : I → ℝ) (nn : ∀ i,0≤f i) :
    ∑ j∈s∪t,f j ≤ (∑ j∈s,f j)+∑ j∈t,f j := by
  have eq := sum_union_inter (s₁:=s) (s₂:=t) (f:=f)
  have low := sum_nonneg (s:=s∩t) (fun j _ => nn j)
  linarith

private theorem sum_charge_union (E : I → ImageEvent X) (A : Finset X) (support : I → Finset X) :
    ∑ j∈A.biUnion (fun x => univ.filter (fun j => x∈support j)),(E j).charge ≤
      ∑ x∈A,pointCharge E support x := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A fresh ih =>
    rw [biUnion_insert,sum_insert fresh,pointCharge]
    exact (union_bound _ _ (fun j => (E j).charge) (fun j => by unfold ImageEvent.charge; positivity)).trans
      (add_le_add le_rfl ih)

/-- Uniform bounds for the load at a single source point and target point
suffice for simultaneous avoidance of all prescribed block images. -/
theorem exists_avoiding_of_point_charges (E : I → ImageEvent X) (k : ℕ) (C : ℝ)
    (bound : ∀ i,(E i).source.card≤k) (small : ∀ i,2*(E i).charge<1)
    (src : ∀ x,pointCharge E (fun j => (E j).source) x≤C)
    (dst : ∀ x,pointCharge E (fun j => (E j).target) x≤C)
    (nn : 0≤C) (budget : 8*k*C≤1) :
    ∃ g : Perm X, ∀ i,¬(E i).Hits g := by
  classical
  apply exists_avoiding_images E small
  intro i
  let S := fun j => (E j).source
  let T := fun j => (E j).target
  let cover := fun (A : Finset X) (F : I → Finset X) => A.biUnion fun x => univ.filter (fun j => x∈F j)
  have one (A : Finset X) (F : I → Finset X) (size : A.card≤k) (load : ∀ x,pointCharge E F x≤C) :
      ∑ j∈cover A F,(E j).charge ≤ k*C := by
    apply (sum_charge_union E A F).trans
    exact (sum_le_sum (fun x (_ : x∈A) => load x)).trans (by
      simpa using mul_le_mul_of_nonneg_right (show (A.card:ℝ)≤k by exact_mod_cast size) nn)
  have sub : nearEvents E i ⊆ cover (S i) S ∪ cover (T i) T := by
    intro j h
    rcases (mem_filter.mp h).2 with h|h
    · obtain ⟨x,hx,hj⟩ := Finset.not_disjoint_iff.mp h
      exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
    · obtain ⟨x,hx,hj⟩ := Finset.not_disjoint_iff.mp h
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
  have nonneg (j : I) : 0≤(E j).charge := by unfold ImageEvent.charge; positivity
  have less := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => nonneg j)
  have both := (union_bound (cover (S i) S) (cover (T i) T) _ nonneg).trans (add_le_add (one _ _ (bound i) src)
      (one _ _ ((E i).same.symm.trans_le (bound i)) dst))
  rw [←mul_sum]
  linarith only [less,both,budget]

#print axioms exists_avoiding_of_point_charges
end
end Erdos722.SubsystemPacking
