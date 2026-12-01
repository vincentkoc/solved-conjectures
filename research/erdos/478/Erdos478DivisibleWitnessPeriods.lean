import Erdos478SharedGapDiscriminant
import Erdos478CompleteEvenCeiling

/-! Splitting on the surviving factorial slots gives a sum of distinct
collision endpoints. For an initial segment of torsion slots the loss is
exactly s(s+1) in the guaranteed deficit. -/
namespace Erdos478.PeriodWitness
open Finset Polynomial EffectiveResolvent

theorem surviving_endpoints {I : Type} [Fintype I] (r : I → ℕ) (S : Finset I)
    (hr : ∀ i,0<r i) {p : ℕ} [Fact p.Prime]
    (simple : (evenGapProduct (ZMod p) r).Separable)
    (split : ∀ i∈S,(descPochhammer (ZMod p) (2*r i)-1).Splits) :
    ((Ico 1 p).image (fun i ↦ i.factorial%p)).card+2*∑ i∈S,r i ≤ p-1 := by
  classical
  let f (i : I) := descPochhammer (ZMod p) (2*r i)-1
  let G := ∏ i∈S,f i
  have sim : G.Separable := simple.of_dvd (prod_dvd_prod_of_subset S univ f (subset_univ _))
  have sp : G.Splits := Splits.prod split
  have cnt : ((Ico 1 p).image (fun i ↦ i.factorial%p)).card+G.roots.toFinset.card≤p-1 := by
    apply FallingGap.card_add_gap_endpoints
    intro z hz
    have h := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz)
    change (∏ i∈S,f i).eval z=0 at h
    rw [eval_prod,Finset.prod_eq_zero_iff] at h
    obtain ⟨i,_,hi⟩ := h
    exact ⟨2*r i,by have := hr i;omega,hi⟩
  have deg (i) : (f i).IsMonicOfDegree (2*r i) := gap_degree _ (by have := hr i;omega)
  rw [Multiset.toFinset_card_of_nodup (nodup_roots sim),←sp.natDegree_eq_card_roots] at cnt
  have mass : G.natDegree=2*∑ i∈S,r i := by
    dsimp only [G]
    rw [natDegree_prod_of_monic _ _ (fun i _ ↦ (deg i).monic),mul_sum]
    exact sum_congr rfl fun i _ ↦ (deg i).natDegree_eq
  rwa [mass] at cnt

def tailMass (n s : ℕ) := n*(n+1)-s*(s+1)

theorem tail_sum {s n : ℕ} (hs : s≤n) :
    2*(∑ i : Fin n with s ≤ i.val, (i.val+1))=tailMass n s := by
  have head : (∑ i : Fin n with i.val < s, (i.val+1))=pairCount s := by
    rw [sum_filter,Fin.sum_univ_eq_sum_range (fun i ↦ if i<s then i+1 else 0),
      ←sum_filter]
    have seteq : (range n).filter (fun i ↦ i<s)=range s := by ext i;simp;omega
    rw [seteq,pairCount,Fin.sum_univ_eq_sum_range (fun i ↦ i+1)]
  have allsum := sum_filter_add_sum_filter_not (univ : Finset (Fin n)) (fun i ↦ i.val<s) (fun i ↦ i.val+1)
  simp only [not_lt] at allsum
  rw [head] at allsum
  change _+_=pairCount n at allsum
  have h₁ := twice_pairCount n
  have h₂ := twice_pairCount s
  unfold tailMass
  omega

def ProgressionWitness (n s p : ℕ) : Prop :=
  p.Prime ∧ (∀ j : ℕ, 0 < j → j ≤ s → 2*j ∣ p-1) ∧
    ((Ico 1 p).image (fun i ↦ i.factorial%p)).card+tailMass n s≤p-1

#print axioms surviving_endpoints
#print axioms tailMass
#print axioms tail_sum
#print axioms ProgressionWitness
end Erdos478.PeriodWitness
