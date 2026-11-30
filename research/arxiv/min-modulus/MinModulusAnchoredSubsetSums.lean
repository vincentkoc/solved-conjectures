import FormalConjectures.Arxiv.«2607.08366».MinModulus
/-! Validity forces distinct subset sums after fixing an anchor, as in Inal's counting bound. -/
noncomputable section
open Finset
namespace Arxiv.«2607.08366».SubgroupPacking
variable {N : ℕ} [NeZero N]
abbrev G (N : ℕ) := ZMod N

def subsetSum (s : Finset (G N)) := ∑ x ∈ s,x

theorem anchored_direction {A s t : Finset (G N)} (valid : IsValidMod A)
    (hs : s ⊆ A.erase 0) (ht : t ⊆ A.erase 0) (ha : 0 ∈ A)
    (card : t.card ≤ s.card) (eq : subsetSum s=subsetSum t) : s=t := by
  classical
  let u := A \ s
  let f := fun x : G N => (if x∈u then 1 else 0 : ℕ)+(if x∈t then 1 else 0)+(if x=0 then s.card-t.card else 0)
  have sA : s ⊆ A := hs.trans (erase_subset _ _)
  have tA : t ⊆ A := ht.trans (erase_subset _ _)
  have uA : u ⊆ A := sdiff_subset
  have C (v : Finset (G N)) (vA : v⊆A) : ∑ x∈A,(if x∈v then 1 else 0 : ℕ)=v.card := by
    rw [←sum_filter]
    have E : A.filter (·∈v)=v := by ext x;simp only [mem_filter];exact and_iff_right_of_imp (fun h => vA h)
    rw [E];simp
  have W (v : Finset (G N)) (vA : v⊆A) : ∑ x∈A,(if x∈v then x else 0)=subsetSum v := by
    rw [←sum_filter]
    have E : A.filter (·∈v)=v := by ext x;simp only [mem_filter];exact and_iff_right_of_imp (fun h => vA h)
    rw [E];rfl
  have count : ∑ x∈A,f x=A.card := by
    simp only [f,sum_add_distrib,C u uA,C t tA,sum_ite_eq',ha,if_true]
    change (A \ s).card+t.card+(s.card-t.card)=A.card
    rw [card_sdiff_of_subset sA]
    have := card_le_card sA
    omega
  have weighted : ∑ x∈A,(f x:G N)*x=∑ x∈A,x := by
    have term x : (f x:G N)*x=(if x∈u then x else 0)+(if x∈t then x else 0) := by
      by_cases z : x=0
      · subst x;simp
      · unfold f
        split_ifs <;> simp_all [two_mul]
    simp only [term,sum_add_distrib,W u uA,W t tA,←eq]
    exact sum_sdiff sA
  have each := valid f count weighted
  apply eq_of_subset_of_card_le _ card
  intro x hx
  by_contra h
  have nz := ne_of_mem_erase (hs hx)
  have o := each x (sA hx)
  simp [f,u,hx,h,nz] at o

theorem anchored_injective {A : Finset (G N)} (v : IsValidMod A) (ha : 0∈A) :
    Set.InjOn subsetSum ((A.erase 0).powerset : Set (Finset (G N))) := by
  intro s hs t ht eq
  rcases le_total t.card s.card with ord|ord
  · exact anchored_direction v (mem_powerset.mp hs) (mem_powerset.mp ht) ha ord eq
  · exact (anchored_direction v (mem_powerset.mp ht) (mem_powerset.mp hs) ha ord eq.symm).symm

#print axioms Arxiv.«2607.08366».SubgroupPacking.anchored_direction
#print axioms Arxiv.«2607.08366».SubgroupPacking.anchored_injective
end Arxiv.«2607.08366».SubgroupPacking
