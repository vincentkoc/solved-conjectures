import Erdos722PartialDesignLinkCounts
import Mathlib.Data.Nat.Choose.Bounds

/-! Intersection counts for partial Steiner families against an arbitrary exposed point set. -/
namespace Erdos722.OddRegularPoisson
open Finset HigherRegularPacking
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem exposed_block_count {r k : ℕ} (D : Finset (Finset X)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (rk : r≤k) (U : Finset X) (a : ℕ) :
    (D.filter (fun A => (A∩U).card=a)).card≤U.card.choose (min a r)*(Fintype.card X)^(r-a) := by
  let j := min a r
  have jr : j≤r := min_le_right ..
  have cover : D.filter (fun A => (A∩U).card=a)⊆(U.powersetCard j).biUnion (star D) := by
    intro A h
    obtain ⟨hA,sz⟩ := mem_filter.mp h
    obtain ⟨J,sub,size⟩ := exists_subset_card_eq (show j≤(A∩U).card by rw [sz];exact min_le_left ..)
    exact mem_biUnion.mpr ⟨J,mem_powersetCard.mpr ⟨sub.trans inter_subset_right,size⟩,
      mem_filter.mpr ⟨hA,sub.trans inter_subset_left⟩⟩
  have weight (J : Finset X) (h : J∈U.powersetCard j) : (star D J).card≤(Fintype.card X)^(r-a) := by
    have pos : 0<(k-j).choose (r-j) := Nat.choose_pos (by omega)
    have link := star_rank_count D uniform thin J (mem_powersetCard.mp h).2 jr
    have sub : r-j=r-a := by dsimp [j];omega
    exact (Nat.le_mul_of_pos_right _ pos).trans (link.trans ((Nat.choose_le_pow ..).trans
      ((Nat.pow_le_pow_left (Nat.sub_le ..) _).trans_eq (by rw [sub]))))
  exact ((card_le_card cover).trans card_biUnion_le).trans ((sum_le_sum weight).trans_eq (by simp [j]))

theorem exposed_pair_count {r k : ℕ} (D : Finset (Finset X)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (rk : r≤k) (U : Finset X) (a b : ℕ)
    (P : Finset (Finset X × Finset X)) (source : ∀ z∈P,z.1∈D ∧ z.2∈D)
    (ranks : ∀ z∈P,(z.1∩U).card=a ∧ (z.2∩U).card=b) :
    P.card≤(U.card.choose (min a r)*U.card.choose (min b r))*
      (Fintype.card X)^((r-a)+(r-b)) := by
  have sub : P⊆(D.filter (fun A => (A∩U).card=a)) ×ˢ (D.filter (fun B => (B∩U).card=b)) := by
    intro z h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(source z h).1,(ranks z h).1⟩,
      mem_filter.mpr ⟨(source z h).2,(ranks z h).2⟩⟩
  have lim := card_le_card sub
  rw [card_product] at lim
  exact lim.trans ((Nat.mul_le_mul (exposed_block_count D uniform thin rk U a)
    (exposed_block_count D uniform thin rk U b)).trans_eq (by rw [pow_add];ac_rfl))

omit [Fintype X] in
theorem contained_block_rigid {r k : ℕ} (D : Finset (Finset X)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (large : 2*r≤k+1)
    {A B C : Finset X} (a : A∈D) (b : B∈D) (c : C∈D) (sub : C⊆A∪B) : C=A ∨ C=B := by
  by_contra! other
  have decomp : C∩A ∪ C∩B=C := by rw [←inter_union_distrib_left,inter_eq_left.mpr sub]
  have lim := card_union_le (C∩A) (C∩B)
  rw [decomp,uniform C c] at lim
  have ca := thin C c A a other.1
  have cb := thin C c B b other.2
  omega

#print axioms exposed_block_count
#print axioms exposed_pair_count
#print axioms contained_block_rigid
end
end Erdos722.OddRegularPoisson
