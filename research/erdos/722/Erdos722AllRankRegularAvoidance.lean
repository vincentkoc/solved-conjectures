import Erdos722UniformRegularPackingLimit

/-! Every sufficiently large group of a given order satisfies the same quantitative
estimate for every partial design of the given rank and block size. -/
namespace Erdos722.HigherRegularPacking
open Finset Filter Topology Equiv
open scoped Classical
noncomputable section

theorem uniform_partial_failure_bound {r k : ℕ} (rank : 2≤r) (large : 2*r<k) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ v : ℕ in atTop,∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=v →
      ∀ D : Finset (Finset G),(∀ A∈D,A.card=k) → (∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) →
        ((failingLabels D).card:ℝ)/v.factorial<boundaryCost r k+ε := by
  filter_upwards [(failure_envelope_limit rank large).eventually_lt_const
    (by linarith : boundaryCost r k<boundaryCost r k+ε),eventually_ge_atTop (2*k)]
    with v bound room
  intro G _ _ order D uniform thin
  subst v
  exact (failing_label_fraction D uniform thin (by omega) (by omega) room).trans_lt bound

theorem eventual_regular_avoidance {r k : ℕ} (rank : 2≤r) (large : 2*r<k) :
    ∀ᶠ v : ℕ in atTop,∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=v →
      ∀ D : Finset (Finset G),(∀ A∈D,A.card=k) → (∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) →
        ∃ e : Perm G,∀ g : G,g≠1 → ∀ A∈D,∀ B∈D,¬CyclicPacking.translateMatch A B (Equiv.mulRight g) e := by
  have ep : 0<1-boundaryCost r k := sub_pos.mpr (boundary_cost_lt_one rank)
  filter_upwards [uniform_partial_failure_bound rank large ep] with v good
  intro G _ _ order D uniform thin
  have small := good G order D uniform thin
  rw [add_sub_cancel,div_lt_one (by positivity : (0:ℝ)<v.factorial)] at small
  have card : (failingLabels D).card<(univ : Finset (Perm G)).card := by
    rw [card_univ,Fintype.card_perm,order]
    exact_mod_cast small
  obtain ⟨e,_,clear⟩ := exists_mem_notMem_of_card_lt_card card
  exact ⟨e,fun g ng A a B b hit => clear (mem_filter.mpr ⟨mem_univ _,g,ng,A,a,B,b,hit⟩)⟩

#print axioms uniform_partial_failure_bound
#print axioms eventual_regular_avoidance
end
end Erdos722.HigherRegularPacking
