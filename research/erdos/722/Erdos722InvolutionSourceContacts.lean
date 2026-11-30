import Erdos722InvolutionFibreTotals
import Erdos722MarkedWinnerContacts

/-! Proper contacts save one power of the order in every stable event.
A mark is proper when it touches the exposed points and also leaves them. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv OddRegularPoisson CyclicPacking RegularPacking
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

def properMarks (P : Finset (Finset X×Finset X)) (U : Finset X) :=
  (markedContacts P pairPoints U).filter fun z => ¬pairPoints z⊆U

theorem mem_proper_marks {P : Finset (Finset X×Finset X)} {U : Finset X} {z : Finset X×Finset X} :
    z∈properMarks P U ↔ z∈P ∧ ¬Disjoint (pairPoints z) U ∧ ¬pairPoints z⊆U := by
  simp [properMarks,markedContacts,and_assoc]

theorem meets_pair {z : Finset X×Finset X} {U : Finset X} (touch : ¬Disjoint (pairPoints z) U) :
    0<(z.1∩U).card+(z.2∩U).card := by
  obtain ⟨x,h⟩ := not_disjoint_iff_nonempty_inter.mp touch
  obtain ⟨inside,u⟩ := mem_inter.mp h
  rcases mem_union.mp inside with a|b
  · have := card_pos.mpr (show (z.1∩U).Nonempty from ⟨x,mem_inter.mpr ⟨a,u⟩⟩);omega
  · have := card_pos.mpr (show (z.2∩U).Nonempty from ⟨x,mem_inter.mpr ⟨b,u⟩⟩);omega

theorem proper_inter_lt {A U : Finset X} (esc : ¬A⊆U) : (A∩U).card<A.card := by
  apply card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,fun e => esc (e ▸ inter_subset_right (s₁:=A) (s₂:=U))⟩

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem stable_total {r : ℕ} (rank : 0<r) (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (U : Finset G) (room : 2*(U.card+2*(2*r))≤Fintype.card G) {s : G} (ord : orderOf s=2)
    (V : Finset (Perm G)) (stable : ∀ g∈V,∀ h∈pinnedFibre U g,h∈V) :
    (∑ h∈V,markedCount (mixedSources D) (mixedTargets s (2*r)) h)≤localBudget U.card (2*r)*V.card := by
  simpa only [pow_zero,one_mul,mixedSources] using stable_mixed_winners (δ:=0) rank D D
    (Subset.rfl) uniform thin U room (orientedSources D) (Subset.rfl) ord
    (fun _ _ => Or.inl rfl) (fun _ _ => Or.inl rfl) V stable

theorem stable_proper {r : ℕ} (rank : 0<r) (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (U : Finset G) (room : 2*(U.card+2*(2*r))≤Fintype.card G) {s : G} (ord : orderOf s=2)
    (V : Finset (Perm G)) (stable : ∀ g∈V,∀ h∈pinnedFibre U g,h∈V) :
    Fintype.card G*(∑ h∈V,markedCount (properMarks (mixedSources D) U) (mixedTargets s (2*r)) h)≤
      localBudget U.card (2*r)*V.card := by
  let Q := properMarks (mixedSources D) U
  have sub : Q⊆mixedSources D := fun _ hz => (mem_proper_marks.mp hz).1
  let P := D.filter fun A => singleMark A∈Q
  let R := (orientedSources D).filter fun z => z∈Q
  have one (A : Finset G) (ha : A∈P) : 1=0 ∨ (1=1 ∧ 0<(A∩U).card ∧ (A∩U).card<2*r) := by
    obtain ⟨mem,ok⟩ := mem_filter.mp ha
    obtain ⟨_,touch,esc⟩ := mem_proper_marks.mp ok
    have eq : pairPoints (singleMark A)=A := union_empty A
    rw [eq] at touch esc
    exact Or.inr ⟨rfl,card_pos.mpr (not_disjoint_iff_nonempty_inter.mp touch),(proper_inter_lt esc).trans_eq (uniform A mem)⟩
  have two (z : Finset G×Finset G) (hz : z∈R) : 1=0 ∨ (1=1 ∧
      0<(z.1∩U).card+(z.2∩U).card ∧ min (z.1∩U).card (z.2∩U).card<2*r) := by
    obtain ⟨mem,ok⟩ := mem_filter.mp hz
    obtain ⟨_,touch,esc⟩ := mem_proper_marks.mp ok
    obtain ⟨⟨a,b⟩,_,_⟩ := oriented_source_data D mem
    refine Or.inr ⟨rfl,meets_pair touch,?_⟩
    by_cases inside : z.1⊆U
    · have out : ¬z.2⊆U := fun h => esc (union_subset inside h)
      exact lt_of_le_of_lt (min_le_right ..) ((proper_inter_lt out).trans_eq (uniform _ b))
    · exact lt_of_le_of_lt (min_le_left ..) ((proper_inter_lt inside).trans_eq (uniform _ a))
  have ans := stable_mixed_winners rank D P (filter_subset ..) uniform thin U room R (filter_subset ..)
    ord one two V stable
  change Fintype.card G*(∑ h∈V,markedCount Q _ h)≤_
  rw [source_partition D Q sub]
  simpa only [pow_one] using ans

#print axioms properMarks
#print axioms mem_proper_marks
#print axioms meets_pair
#print axioms proper_inter_lt
#print axioms stable_total
#print axioms stable_proper
end
end Erdos722.PrescribedInvolution
