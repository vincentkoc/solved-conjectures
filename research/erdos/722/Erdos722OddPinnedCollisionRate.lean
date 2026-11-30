import Erdos722ConditionalMarkedWinners
import Erdos722RegularPairTargets

/-! Under a prescribed marked block image, all other pairs meeting its source have conditional
expected collision count at most a fixed constant divided by the group order. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv PoissonOverlap
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def otherTouchingPairs (P : Finset (Finset G × Finset G)) (s : Finset G × Finset G) :=
  (markedContacts P pairPoints (pairPoints s)).erase s

def oddPairBudget (k : ℕ) := ((k+1)^2*(2^(2*k))^2)*(k.factorial*2^(2*k))

theorem anchored_pair_bound {r k : ℕ} (rank : 0<r) (size : k=2*r+1)
    (D : Finset (Finset G)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (large : 8*k≤Fintype.card G)
    (P : Finset (Finset G × Finset G)) (source : ∀ z∈P,z.1∈D ∧ z.2∈D)
    (apart : ∀ z∈P,Disjoint z.1 z.2) {s : Finset G × Finset G} (src : s∈P) (oriented : s.swap∉P)
    (V : Finset (Perm G)) (stable : ∀ g∈V,∀ h∈pinnedFibre (pairPoints s) g,h∈V) :
    Fintype.card G*(∑ h∈V,(markedWinners (otherTouchingPairs P s) (regularPairTargets G k) h).card)≤
      oddPairBudget k*V.card := by
  let U := pairPoints s
  let Q := otherTouchingPairs P s
  have count : U.card=2*k := by
    rw [show U=s.1∪s.2 from rfl,card_union_of_disjoint (apart s src),uniform _ (source s src).1,
      uniform _ (source s src).2,two_mul]
  have room : 2*(U.card+2*k)≤Fintype.card G := by rw [count];omega
  have incl : Q⊆P := fun _ hz => (mem_filter.mp (mem_of_mem_erase hz)).1
  have gain (z : Finset G × Finset G) (hz : z∈Q) : 1≤exposureSaving k (z.1∩U).card (z.2∩U).card := by
    have edges := source z (incl hz)
    have rev : (z.1,z.2)≠(s.2,s.1) := by
      intro h
      have eq : z=s.swap := h
      exact oriented (eq ▸ incl hz)
    have val := touched_other_saving size D uniform thin (source s src).1 (source s src).2
      edges.1 edges.2 (apart z (incl hz)) (ne_of_mem_erase hz) rev (mem_filter.mp (mem_of_mem_erase hz)).2
    exact val.ge
  have lim := conditioned_winner_sum rank size D uniform thin U room Q (regularPairTargets G k)
    (fun z hz => source z (incl hz)) (fun z hz => apart z (incl hz)) (fun _ h => (mem_filter.mp h).2)
    gain V stable
  simpa only [pow_one,count,oddPairBudget] using lim

theorem anchored_marked_fibre_bound {r k : ℕ} (rank : 0<r) (size : k=2*r+1)
    (D : Finset (Finset G)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (large : 8*k≤Fintype.card G)
    (P : Finset (Finset G × Finset G)) (source : ∀ z∈P,z.1∈D ∧ z.2∈D)
    (apart : ∀ z∈P,Disjoint z.1 z.2) {s : Finset G × Finset G} (src : s∈P) (oriented : s.swap∉P)
    (t : Finset G × Finset G) :
    let V := pairFibre s.1 t.1 s.2 t.2
    Fintype.card G*(∑ h∈V,(markedWinners (otherTouchingPairs P s) (regularPairTargets G k) h).card)≤
      oddPairBudget k*V.card :=
  anchored_pair_bound rank size D uniform thin large P source apart src oriented _
    (marked_fibre_stable s.1 s.2 t.1 t.2)

#print axioms otherTouchingPairs
#print axioms oddPairBudget
#print axioms anchored_pair_bound
#print axioms anchored_marked_fibre_bound
end
end Erdos722.OddRegularPoisson
