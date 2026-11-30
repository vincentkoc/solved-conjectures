import Erdos722InvolutionFixedCounts

/-! Union estimates for the family of blocks fixed by at least one involution. -/
namespace Erdos722.RegularPoisson
open Finset RegularPacking
open scoped Classical
noncomputable section

theorem union_overlap_error {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (I : Finset X) (F : X → Finset Y) (M : ℕ)
    (pair : ∀ i∈I,∀ j∈I,i≠j → (F i ∩ F j).card≤M) :
    ∑ i∈I,(F i).card ≤ (I.biUnion F).card + I.card^2*M := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    let U := I.biUnion F
    have old : ∑ j∈I,(F j).card ≤ U.card+I.card^2*M :=
      ih (fun a ha b hb => pair a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
    have cover : F i ∩ U ⊆ I.biUnion (fun j => F i ∩ F j) := by
      intro x hx
      obtain ⟨fi,fu⟩ := mem_inter.mp hx
      obtain ⟨j,hj,fj⟩ := mem_biUnion.mp fu
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨fi,fj⟩⟩
    have budget : (F i∩U).card ≤ I.card*M := by
      calc
        _ ≤ ∑ j∈I,(F i ∩ F j).card := (card_le_card cover).trans (card_biUnion_le ..)
        _ ≤ ∑ _j∈I,M := sum_le_sum fun j hj =>
          pair i (mem_insert_self ..) j (mem_insert_of_mem hj) (fun e => hi (e ▸ hj))
        _ = _ := by simp
    have ab := card_union_add_card_inter (F i) U
    have linear : I.card*M+I.card^2*M ≤ (I.card+1)^2*M := by
      nlinarith [Nat.zero_le (I.card*M)]
    simp only [sum_insert hi,biUnion_insert,card_insert_of_notMem hi]
    change _ ≤ (F i ∪ U).card+_
    omega

variable {G : Type*} [Group G] [Fintype G]

def involutions (G : Type*) [Group G] [Fintype G] : Finset G :=
  univ.filter fun g => orderOf g=2

def involutionBlocks (G : Type*) [Group G] [Fintype G] (k : ℕ) : Finset (Finset G) :=
  (involutions G).biUnion fun g => fixedBlocks g k

theorem involution_union_counts (m : ℕ) :
    (involutionBlocks G (2*m)).card ≤ (involutions G).card*(Fintype.card G/2).choose m ∧
    (involutions G).card*(Fintype.card G/2).choose m ≤
      (involutionBlocks G (2*m)).card + (involutions G).card^2*(Fintype.card G)^(2*m/4) := by
  let I := involutions G
  let F (g : G) := fixedBlocks g (2*m)
  have flags : ∑ g∈I,(F g).card=I.card*(Fintype.card G/2).choose m := by
    have each (g : G) (hg : g ∈ I) : (F g).card=(Fintype.card G/2).choose m :=
      involution_fixed_count (mem_filter.mp hg).2 m
    rw [sum_congr rfl each,sum_const,nsmul_eq_mul,Nat.cast_id]
  constructor
  · exact (card_biUnion_le ..).trans flags.le
  · rw [←flags]
    apply union_overlap_error
    intro g hg h hh ne
    exact two_involutions_fixed_bound (mem_filter.mp hg).2 (mem_filter.mp hh).2 ne _

#print axioms union_overlap_error
#print axioms involution_union_counts
end
end Erdos722.RegularPoisson
