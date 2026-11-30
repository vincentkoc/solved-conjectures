import Erdos722OddPinnedCollisionRate
import Erdos722MarkedPoissonComparison
import Erdos722MarkedFibreIndependence

/-! Cost of the distinguished pair before it was forced, and a uniform conditional bound for the
total number of successful marked pairs. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv CyclicPacking PoissonOverlap
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem distinguished_pair_rate {k : ℕ} (size : 2≤k) (large : 4*k≤Fintype.card G)
    (P : Finset (Finset G × Finset G)) {s : Finset G × Finset G} (src : s∈ambientPairs G k) :
    (Fintype.card G)^(k-1)*(∑ g : Perm G,if s∈markedWinners P (regularPairTargets G k) g then 1 else 0)≤
      (k.factorial*2^(2*k))*(Fintype.card G).factorial := by
  classical
  let V := univ.filter fun g : Perm G => s∈markedWinners P (regularPairTargets G k) g
  obtain ⟨a,b,d⟩ := mem_ambientPairs.mp src
  have all : pinnedFibre (∅ : Finset G) (1 : Perm G)=univ := by ext g;simp [pinnedFibre]
  have incl : V⊆pinnedFibre ∅ (1 : Perm G) := by rw [all];exact subset_univ _
  have hit (g : Perm G) (h : g∈V) : ∃ c : G,translateMatch s.1 s.2 (Equiv.mulRight c) g :=
    (mem_filter.mp ((mem_filter.mp (mem_filter.mp h).2).2)).2
  have lim := scaled_conditional_translate_count d (a.trans b.symm) (d:=k-1) (U:=∅)
    (by simp only [inter_empty,card_empty,a,matchingDimension];split <;> omega)
    (by simp only [card_empty,zero_add,a];omega) (1 : Perm G) V incl hit
  rw [pinned_fibre_card,card_empty,Nat.sub_zero,a] at lim
  simpa only [V,card_filter] using lim

theorem all_marked_fibre_bound {r k : ℕ} (rank : 0<r) (size : k=2*r+1)
    (D : Finset (Finset G)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (large : 8*k≤Fintype.card G)
    (P : Finset (Finset G × Finset G)) (source : ∀ z∈P,z.1∈D ∧ z.2∈D)
    (apart : ∀ z∈P,Disjoint z.1 z.2) {s : Finset G × Finset G} (src : s∈ambientPairs G k)
    (V : Finset (Perm G)) (stable : ∀ g∈V,∀ h∈pinnedFibre (pairPoints s) g,h∈V) :
    (∑ h∈V,markedCount P (regularPairTargets G k) h)≤oddPairBudget k*V.card := by
  obtain ⟨sa,sb,sd⟩ := mem_ambientPairs.mp src
  have pts : (pairPoints s).card=2*k := by rw [pairPoints,card_union_of_disjoint sd,sa,sb,two_mul]
  have room : 2*((pairPoints s).card+2*k)≤Fintype.card G := by rw [pts];omega
  have lim := conditioned_winner_sum rank size D uniform thin (pairPoints s) room P (regularPairTargets G k)
    source apart (fun _ h => (mem_filter.mp h).2) (δ:=0) (fun _ _ => Nat.zero_le _) V stable
  simpa only [pts,oddPairBudget,pow_zero,one_mul,markedCount] using lim

omit [Group G] in
theorem force_count_bound {k A B : ℕ} {s t : Finset G × Finset G}
    (src : s∈ambientPairs G k) (dst : t∈ambientPairs G k) (f : Perm G → ℕ)
    (lim : A*(∑ h∈pairFibre s.1 t.1 s.2 t.2,f h)≤B*(pairFibre s.1 t.1 s.2 t.2).card) :
    A*(∑ g : Perm G,f (forceMarked s.1 s.2 t.1 t.2 g))≤B*(Fintype.card G).factorial := by
  have eq := old_image_forced_count src dst (fun _ h => f h)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at eq
  rw [eq,←uniform_marked_fibre_size src dst]
  calc
    _=(ambientPairs G k).card*(A*∑ h∈pairFibre s.1 t.1 s.2 t.2,f h) := by ac_rfl
    _≤_ := Nat.mul_le_mul_left _ lim
    _=_ := by ac_rfl

theorem all_forced_winners_bound {r k : ℕ} (rank : 0<r) (size : k=2*r+1)
    (D : Finset (Finset G)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (large : 8*k≤Fintype.card G)
    (P : Finset (Finset G × Finset G)) (source : ∀ z∈P,z.1∈D ∧ z.2∈D)
    (apart : ∀ z∈P,Disjoint z.1 z.2) {s t : Finset G × Finset G}
    (src : s∈ambientPairs G k) (dst : t∈ambientPairs G k) :
    (∑ g : Perm G,markedCount P (regularPairTargets G k) (forceMarked s.1 s.2 t.1 t.2 g))≤
      oddPairBudget k*(Fintype.card G).factorial := by
  have lim := all_marked_fibre_bound rank size D uniform thin large P source apart src _
    (marked_fibre_stable s.1 s.2 t.1 t.2)
  simpa only [one_mul] using force_count_bound (A:=1) src dst (markedCount P (regularPairTargets G k))
    (by simpa only [one_mul] using lim : 1*_≤oddPairBudget k*_)

#print axioms force_count_bound
#print axioms distinguished_pair_rate
#print axioms all_marked_fibre_bound
#print axioms all_forced_winners_bound
end
end Erdos722.OddRegularPoisson
