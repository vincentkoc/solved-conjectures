import Erdos722RankedPartialDesignPairs
import Erdos722CriticalSphereDecay
import Erdos722SteinerBlockContacts

/-! One-point target degrees suffice for every positive intersection rank of a partial source design. -/
namespace Erdos722.SparseTarget
open Finset PoissonOverlap HigherRegularPacking GlobalOverlap
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem partial_rank_choices {r k i : ℕ} {D : Finset (Finset X)}
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (ir : i≤r) (rk : r≤k) {A : Finset X} (a : A∈D) :
    (neighbors D A i).card ≤ k.choose i*(Fintype.card X)^(r-i) := by
  have pos : 0<(k-i).choose (r-i) := Nat.choose_pos (by omega)
  have bound := rank_neighbor_count D uniform thin ir a
  have lim : (Fintype.card X-i).choose (r-i)≤(Fintype.card X)^(r-i) :=
    (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  exact (Nat.le_mul_of_pos_right _ pos).trans (bound.trans (Nat.mul_le_mul_left _ lim))

theorem partial_point_load {r k : ℕ} {D : Finset (Finset X)}
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (rank : 1≤r) (rk : r≤k) (x : X) : pointLoad D x ≤ (Fintype.card X)^(r-1) := by
  have pos : 0<(k-1).choose (r-1) := Nat.choose_pos (by omega)
  have bound := star_rank_count D uniform thin {x} (j:=1) (by simp) rank
  have lim : (Fintype.card X-1).choose (r-1)≤(Fintype.card X)^(r-1) :=
    (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  simpa [HigherRegularPacking.star,pointLoad] using (Nat.le_mul_of_pos_right _ pos).trans (bound.trans lim)

omit [Fintype X] in
theorem touching_cap {T : Finset (Finset X)} {K : ℕ} (degrees : ∀ x,pointLoad T x≤K) (B : Finset X) :
    (touching B T).card ≤ B.card*K := by
  exact (contact_bound T B).trans ((sum_le_sum fun x _ => degrees x).trans_eq (by simp))

omit [Fintype X] in
theorem rank_target_cap {T : Finset (Finset X)} {K i : ℕ} (degrees : ∀ x,pointLoad T x≤K)
    (B : Finset X) (pos : 0 < i) : (neighbors T B i).card ≤ B.card*K := by
  apply (card_le_card (t:=touching B T) ?_).trans (touching_cap degrees B)
  intro A hA
  obtain ⟨a,size⟩ := mem_filter.mp hA
  obtain ⟨x,hx⟩ := card_pos.mp (size.symm ▸ pos)
  exact mem_filter.mpr ⟨a,not_disjoint_iff.mpr ⟨x,(mem_inter.mp hx).1,(mem_inter.mp hx).2⟩⟩

#print axioms partial_rank_choices
#print axioms partial_point_load
#print axioms touching_cap
#print axioms rank_target_cap
end
end Erdos722.SparseTarget
