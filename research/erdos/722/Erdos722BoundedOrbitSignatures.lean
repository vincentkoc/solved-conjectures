import Erdos722PointedInvariantCensus
import Erdos722InvolutionLeadingTerm

/-! A derangement has at most half as many orbit labels as points. The top
binomial term of the stable-subset count retains this factor at every rank. -/
namespace Erdos722.CriticalOrbitPacking
open Finset Equiv CriticalDirections Filter Topology HigherRegularPacking
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]

def stableBound (v j : ℕ) := (v/2).choose j+j*v^(j-1)

private theorem bounded_subsets (O : Finset Y) (j v : ℕ) (small : O.card≤v/2) (pos : 1≤v) :
    (subsetsThrough O j).card ≤ stableBound v j := by
  cases j with
  | zero =>
    have sub : subsetsThrough O 0 ⊆ O.powersetCard 0 := by
      intro U hu
      obtain ⟨h,c⟩ := mem_subsetsThrough.mp hu
      exact mem_powersetCard.mpr ⟨h,by omega⟩
    simpa [stableBound] using card_le_card sub
  | succ j =>
    have sub : subsetsThrough O (j+1) ⊆ O.powersetCard (j+1) ∪ subsetsThrough O j := by
      intro U hu
      obtain ⟨h,c⟩ := mem_subsetsThrough.mp hu
      by_cases hi : U.card=j+1
      · exact mem_union_left _ (mem_powersetCard.mpr ⟨h,hi⟩)
      · exact mem_union_right _ (mem_subsetsThrough.mpr ⟨h,by omega⟩)
    apply (card_le_card sub).trans (card_union_le .. |>.trans ?_)
    rw [card_powersetCard]
    exact Nat.add_le_add (Nat.choose_le_choose _ small)
      (subsetsThrough_bound O j v pos (small.trans (Nat.div_le_self ..)))

omit [DecidableEq X] in
theorem orbit_budget (s : Perm X) (free : ∀ x,s x≠x) :
    (orbitLabels s univ).card≤Fintype.card X/2 := by
  have h := double_labels_le s free (U:=univ) (by simp)
  rw [card_univ] at h
  omega

theorem stable_count (s : Perm X) (free : ∀ x,s x≠x) (r : ℕ) (pos : 1≤Fintype.card X) :
    (stableBlocks s (2*r)).card ≤ stableBound (Fintype.card X) r := by
  apply le_trans _ (bounded_subsets (orbitLabels s univ) r _ (orbit_budget s free) pos)
  apply card_le_card_of_injOn (orbitLabels s)
  · intro U hu
    obtain ⟨sz,st⟩ := (stableBlocks_spec ..).mp hu
    have d := double_labels_le s free st
    exact mem_subsetsThrough.mpr ⟨image_subset_image (subset_univ U),by omega⟩
  · intro U hu V hv e
    exact stable_labels_injective s ((stableBlocks_spec ..).mp hu).2 ((stableBlocks_spec ..).mp hv).2 e

theorem stable_point_count (s : Perm X) (free : ∀ x,s x≠x) (r : ℕ) (x : X) :
    ((stableBlocks s (2*r)).filter (fun U => x∈U)).card≤stableBound (Fintype.card X) (r-1) := by
  let a := signature s x
  have pos : 1≤Fintype.card X := @Fintype.card_pos X _ ⟨x⟩
  apply le_trans _ (bounded_subsets (orbitLabels s univ) (r-1) _ (orbit_budget s free) pos)
  apply card_le_card_of_injOn (fun U => (orbitLabels s U).erase a)
  · intro U hu
    obtain ⟨hb,hx⟩ := mem_filter.mp hu
    obtain ⟨sz,st⟩ := (stableBlocks_spec ..).mp hb
    have d := double_labels_le s free st
    have am : a∈orbitLabels s U := mem_image_of_mem _ hx
    refine mem_subsetsThrough.mpr ⟨(erase_subset ..).trans (image_subset_image (subset_univ U)),?_⟩
    rw [card_erase_of_mem am]
    omega
  · intro U hu V hv eq
    obtain ⟨ub,ux⟩ := mem_filter.mp hu
    obtain ⟨vb,vx⟩ := mem_filter.mp hv
    apply stable_labels_injective s ((stableBlocks_spec ..).mp ub).2 ((stableBlocks_spec ..).mp vb).2
    have au : a∈orbitLabels s U := mem_image_of_mem _ ux
    have av : a∈orbitLabels s V := mem_image_of_mem _ vx
    exact (insert_erase au).symm.trans ((congrArg (insert a) eq).trans (insert_erase av))

theorem stable_scale (j : ℕ) (pos : 1≤j) :
    Tendsto (fun v : ℕ => (stableBound v j:ℝ)/(v:ℝ)^j) atTop (𝓝 ((1/2:ℝ)^j/j.factorial)) := by
  have lim := (normalized_half_choose j).add (tendsto_const_div_atTop_nhds_zero_nat (j:ℝ))
  rw [add_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with v hv
  have p : (v:ℝ)≠0 := by exact_mod_cast hv.ne'
  have poweq : (v:ℝ)^j=(v:ℝ)^(j-1)*v := by rw [←pow_succ,Nat.sub_add_cancel pos]
  simp only [stableBound,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,add_div,poweq]
  field_simp

#print axioms stable_count
#print axioms stable_point_count
#print axioms stable_scale
end
end Erdos722.CriticalOrbitPacking
