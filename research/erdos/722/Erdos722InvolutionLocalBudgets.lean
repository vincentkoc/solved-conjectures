import Erdos722InvolutionMarkedWins
import Erdos722InvolutionPackingCensus

/-! Forcing a winner leaves only proper contacts among the other anchored
winners. Before forcing, the small family supported entirely on the anchor
is bounded by its unconditioned frequency. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv RegularPacking OddRegularPoisson PoissonOverlap
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem marked_count_cover {P A B : Finset (Finset X×Finset X)} (sub : P⊆A∪B)
    (T : Finset (Finset X×Finset X)) (g : Perm X) :
    markedCount P T g≤markedCount A T g+markedCount B T g := by
  unfold markedCount markedWinners
  exact (card_le_card (filter_subset_filter _ sub)).trans (by rw [filter_union];exact card_union_le ..)

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def fullBudget (k : ℕ) := localBudget (2*k) k
def unforcedBudget (k : ℕ) := fullBudget k+(2^(2*k))^2*(k.factorial*2^(2*k))

omit [Group G] in
theorem mixed_support_card {D : Finset (Finset G)} {k : ℕ} (uniform : ∀ A∈D,A.card=k)
    {z : Finset G×Finset G} (src : z∈mixedSources D) : (pairPoints z).card≤2*k := by
  rcases mem_union.mp src with single|pair
  · obtain ⟨A,ha,rfl⟩ := mem_map.mp single
    change (A∪∅).card≤2*k
    rw [union_empty,uniform A ha]
    omega
  · obtain ⟨⟨a,b⟩,apart,_⟩ := oriented_source_data D pair
    rw [pairPoints,card_union_of_disjoint apart,uniform _ a,uniform _ b,two_mul]

theorem other_before_force {r : ℕ} (rank : 0<r) (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    {s : G} (ord : orderOf s=2) (large : 8*(2*r)≤Fintype.card G)
    {a : Finset G×Finset G} (src : a∈mixedSources D) :
    Fintype.card G*(∑ h : Perm G,markedCount (otherTouchingPairs (mixedSources D) a) (mixedTargets s (2*r)) h)≤
      unforcedBudget (2*r)*(Fintype.card G).factorial := by
  let k := 2*r
  let P := mixedSources D
  let T := mixedTargets s k
  let U := pairPoints a
  let R := properMarks P U
  let F := containedMarks P U
  have uc : U.card≤2*k := mixed_support_card uniform src
  have cover : otherTouchingPairs P a⊆R∪F := by
    intro z hz
    have near := mem_of_mem_erase hz
    obtain ⟨mem,touch⟩ := mem_filter.mp near
    by_cases full : pairPoints z⊆U
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,full⟩)
    · exact mem_union_left _ (mem_proper_marks.mpr ⟨mem,touch,full⟩)
  have cap := stable_proper rank D uniform thin U (by dsimp [k] at uc;omega) ord univ (fun _ _ h _ => mem_univ h)
  simp only [card_univ,Fintype.card_perm] at cap
  have a1 := cap.trans (Nat.mul_le_mul_right _ (local_budget_mono uc k))
  have a2 := unconditioned_small_family rank D uniform ord (by omega) F (filter_subset ..)
  have fsize := (contained_mark_bound P U).trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) uc) 2)
  have b2 := a2.trans (Nat.mul_le_mul_right _ fsize)
  calc
    _ ≤ Fintype.card G*(∑ h : Perm G,(markedCount R T h+markedCount F T h)) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun h _ => marked_count_cover cover T h)
    _ = _ := by rw [sum_add_distrib,Nat.mul_add]
    _ ≤ _ := (Nat.add_le_add a1 b2).trans_eq (by dsimp [unforcedBudget,fullBudget,k];ring)

theorem other_after_force {r : ℕ} (rank : 0<r) (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    {s : G} (ord : orderOf s=2) (large : 8*(2*r)≤Fintype.card G)
    {a t : Finset G×Finset G} (src : a∈mixedSources D) (dst : t∈mixedTargets s (2*r)) :
    let V := pairFibre a.1 t.1 a.2 t.2
    Fintype.card G*(∑ h∈V,markedCount (otherTouchingPairs (mixedSources D) a) (mixedTargets s (2*r)) h)≤
      fullBudget (2*r)*V.card := by
  let k := 2*r
  let P := mixedSources D
  let T := mixedTargets s k
  let U := pairPoints a
  let V := pairFibre a.1 t.1 a.2 t.2
  have uc : U.card≤2*k := mixed_support_card uniform src
  have lim := stable_proper rank D uniform thin U (by dsimp [k] at uc;omega) ord V (marked_fibre_stable a.1 a.2 t.1 t.2)
  refine (Nat.mul_le_mul_left _ (sum_le_sum (g:=fun h => markedCount (properMarks P U) T h) ?_)).trans
    (lim.trans (Nat.mul_le_mul_right _ (local_budget_mono uc k)))
  intro h hh
  apply card_le_card
  intro z hz
  obtain ⟨near,hit⟩ := mem_filter.mp hz
  obtain ⟨different,contact⟩ := mem_erase.mp near
  obtain ⟨member,touch⟩ := mem_filter.mp contact
  have images : pairRelabel h a=t := Prod.ext (mem_filter.mp (mem_filter.mp hh).1).2 (mem_filter.mp hh).2
  have anchor : a∈markedWinners P T h := mem_filter.mpr ⟨src,(show pairRelabel h a∈T by rwa [images])⟩
  have win : z∈markedWinners P T h := mem_filter.mpr ⟨member,hit⟩
  exact mem_filter.mpr ⟨mem_proper_marks.mpr ⟨member,touch,fun sub =>
    different (contained_winner_eq rank D uniform thin ord h anchor win sub)⟩,hit⟩

#print axioms marked_count_cover
#print axioms fullBudget
#print axioms unforcedBudget
#print axioms mixed_support_card
#print axioms other_before_force
#print axioms other_after_force
end
end Erdos722.PrescribedInvolution
