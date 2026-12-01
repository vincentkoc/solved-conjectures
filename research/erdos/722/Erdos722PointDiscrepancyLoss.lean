import Erdos722PairCircleReplication

/-! Circles meeting a prescribed set of changed points exactly once,
using only point and pair replication in a Steiner triple design. -/
namespace Erdos722.CircleTestDistance
open Finset OffPencil
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V]

noncomputable def isolatedAt (D : Finset (Finset V)) (S : Finset V) (x : V) :=
  D.filter (fun B ↦ x∈B ∧ ∀ y∈S,y∈B → y=x)

theorem isolated_at_lower {D : Finset (Finset V)} {q : ℕ} (st : D.IsBlockDesign 3 (q+1))
    (large : 2≤q) (order : Fintype.card V=q^2+1) {S : Finset V} {x : V} (hx : x∈S) :
    (q+1)*(q+1-S.card)≤(isolatedAt D S x).card := by
  classical
  let P := D.filter (fun B ↦ x∈B)
  let pair (y : V) := D.filter (fun B ↦ x∈B ∧ y∈B)
  let bad := (S.erase x).biUnion pair
  have cover : P⊆isolatedAt D S x∪bad := by
    intro B hB
    obtain ⟨hD,xb⟩ := mem_filter.mp hB
    by_cases good : ∀ y∈S,y∈B → y=x
    · exact mem_union_left _ (mem_filter.mpr ⟨hD,xb,good⟩)
    · push Not at good
      obtain ⟨y,ys,yb,diff⟩ := good
      exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨diff,ys⟩,mem_filter.mpr ⟨hD,xb,yb⟩⟩)
  have used : bad.card≤(S.card-1)*(q+1) := calc
    _ ≤ ∑ y∈S.erase x,(pair y).card := card_biUnion_le
    _ = ∑ _y∈S.erase x,(q+1) := sum_congr rfl fun y hy ↦ pair_replication large order st (mem_erase.mp hy).1.symm
    _ = _ := by simp [card_erase_of_mem hx]
  have bound := (card_le_card cover).trans (card_union_le ..)
  have pc : P.card=q*(q+1) := (quadratic_design_counts large order D st x).2.1
  rw [pc] at bound
  by_cases small : S.card≤q+1
  · have nonempty := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
    have h : (q+1-S.card)+(S.card-1)=q := by omega
    have eq := congrArg (·*(q+1)) h
    rw [Nat.add_mul,Nat.mul_comm (q+1-S.card)] at eq
    omega
  · simp [Nat.sub_eq_zero_of_le (by omega : q+1≤S.card)]

theorem many_isolated {D : Finset (Finset V)} {q : ℕ} (st : D.IsBlockDesign 3 (q+1)) (large : 2≤q)
    (order : Fintype.card V=q^2+1) (S : Finset V) :
    S.card*((q+1)*(q+1-S.card))≤(S.biUnion (isolatedAt D S)).card := by
  classical
  have dis : (S:Set V).PairwiseDisjoint (isolatedAt D S) := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro B bx by'
    exact ne ((mem_filter.mp bx).2.2 y hy (mem_filter.mp by').2.1).symm
  rw [card_biUnion dis]
  simpa using (sum_le_sum fun x (hx : x∈S) ↦ isolated_at_lower st large order hx)

end Erdos722.CircleTestDistance

#print axioms Erdos722.CircleTestDistance.isolatedAt
#print axioms Erdos722.CircleTestDistance.isolated_at_lower
#print axioms Erdos722.CircleTestDistance.many_isolated
