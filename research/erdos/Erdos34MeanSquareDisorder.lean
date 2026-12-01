import Erdos34ConsecutiveSumTransfer
import Erdos34PrefixExcessEnergy

/-! A two-sided finite comparison with the identity. The same exceptional cuts
control both directions and their number is paid for by the squared displacement. -/

open Finset Erdos34PermutationPrefixSums Erdos34ConsecutiveSumTransfer Erdos34PrefixExcessEnergy
open scoped Pointwise

namespace Erdos34MeanSquareDisorder

def exceptional {n : ℕ} (p : Equiv.Perm (Fin n)) (H : ℕ) : Finset (Fin (n+1)) :=
  univ.filter (fun c => (H:ℤ)<excess p c)

theorem budget {n : ℕ} (p : Equiv.Perm (Fin n)) (H : ℕ) :
    2*((H:ℤ)+1)*(exceptional p H).card ≤ energy p := by
  let E := exceptional p H
  have hb : ∑ _c∈E,((H:ℤ)+1) ≤ ∑ c∈E,excess p c := by
    apply sum_le_sum
    intro c hc
    exact (mem_filter.mp hc).2
  have nonneg := sum_le_sum_of_subset_of_nonneg (s:=E) (t:=univ)
    (f:=excess p) (subset_univ E) (fun i _ _ => excess_nonneg p i)
  rw [←energy_identity]
  change 2*((H:ℤ)+1)*E.card ≤ _
  simp only [sum_const,nsmul_eq_mul] at hb
  linarith only [show ((H:ℤ)+1)*E.card ≤ ∑ c∈E,excess p c by simpa only [mul_comm] using hb,nonneg]

theorem width {a : ℤ} (H : ℕ) :
    ((Icc a (a+H))-(Icc a (a+H))).card ≤ 2*H+1 := by
  have sub : Icc a (a+H)-Icc a (a+H) ⊆ Icc (-(H:ℤ)) H := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
    simp only [mem_Icc] at hx hy ⊢
    omega
  apply (card_le_card sub).trans
  rw [Int.card_Icc]
  omega

theorem two_way {n : ℕ} (p : Equiv.Perm (Fin n)) (H : ℕ) :
    let A := (Erdos34.consecutiveSums n p).card
    let B := (Erdos34.consecutiveSums n (Equiv.refl _)).card
    let E := (exceptional p H).card
    A ≤ B*(2*H+1)+E*n ∧ B ≤ A*(2*H+1)+E*n := by
  let E := exceptional p H
  have cap {c : Fin (n+1)} (hc : c∉E) : excess p c≤(H:ℤ) := by
    simpa only [E,exceptional,mem_filter,mem_univ,true_and,not_lt] using hc
  have one := permutation_transfer p (Equiv.refl _) E (Icc 0 (0+(H:ℤ)))
    (fun c hc => mem_Icc.mpr ⟨excess_nonneg p c,by simpa only [zero_add,excess] using cap hc⟩)
  have two := permutation_transfer (Equiv.refl _) p E (Icc (-(H:ℤ)) (-(H:ℤ)+H)) (by
    intro c hc
    have h := cap hc
    have l := excess_nonneg p c
    unfold excess at h l
    exact mem_Icc.mpr ⟨by omega,by omega⟩)
  constructor
  · exact one.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (width H)) _)
  · exact two.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (width H)) _)

end Erdos34MeanSquareDisorder
