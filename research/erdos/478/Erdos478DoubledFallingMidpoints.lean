import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic

/-! At an integral midpoint of a doubled consecutive product, at most
two factors have absolute value one and every other factor has size
at least three. This gives a uniform sign-preserving perturbation. -/
namespace Erdos478.MultiplicativeErasures
open Finset
noncomputable section

def doubledFalling (k : ℕ) (z : ℤ) : ℤ :=
  ∏ j∈range k,(z-2*(j:ℤ))

theorem midpoint_product_lower (k i : ℕ) :
    3^(k-2) ≤ (doubledFalling k (2*(i:ℤ)-1)).natAbs := by
  classical
  let F (j : ℕ) := (2*(i:ℤ)-1-2*(j:ℤ)).natAbs
  let T := range k \ {i,i-1}
  have small : ({i,i-1} : Finset ℕ).card≤2 := (card_insert_le ..).trans_eq (by simp)
  have count : k-2≤T.card := by
    have h := card_sdiff_add_card_inter (range k) {i,i-1}
    have near := (card_le_card (inter_subset_right (s₁:=range k) (s₂:={i,i-1}))).trans small
    change k-2≤(range k \ {i,i-1}).card
    rw [card_range] at h
    omega
  have one (j : ℕ) : 1≤F j := by dsimp [F];omega
  have three (j : ℕ) (hj : j∈T) : 3≤F j := by
    have out := (mem_sdiff.mp hj).2
    simp only [mem_insert,mem_singleton,not_or] at out
    dsimp [F]
    omega
  calc
    _ ≤ 3^T.card := Nat.pow_le_pow_right (by decide) count
    _ = ∏ _j∈T,3 := by simp
    _ ≤ ∏ j∈T,F j := prod_le_prod' (fun j hj => three j hj)
    _ ≤ ∏ j∈range k,F j := prod_le_prod_of_subset_of_one_le' sdiff_subset (fun j _ _ => one j)
    _ = _ := (map_prod Int.natAbsHom (fun j : ℕ => 2*(i:ℤ)-1-2*(j:ℤ)) (range k)).symm

theorem midpoint_exceeds_perturbation {k : ℕ} (large : 6≤k) (i : ℕ) :
    2^k < (doubledFalling k (2*(i:ℤ)-1)).natAbs := by
  have power (n : ℕ) : (2:ℕ)^(n+6)<3^(n+4) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n+1+6=(n+6)+1 by omega,show n+1+4=(n+4)+1 by omega,pow_succ 2 (n+6),pow_succ 3 (n+4)]
      omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
  exact (show 2^(6+j)<3^(6+j-2) by simpa only [show 6+j=j+6 by omega,show j+6-2=j+4 by omega] using power j).trans_le
    (midpoint_product_lower _ _)

#print axioms midpoint_product_lower
#print axioms midpoint_exceeds_perturbation
end
end Erdos478.MultiplicativeErasures
