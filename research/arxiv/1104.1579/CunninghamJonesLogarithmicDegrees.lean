import CunninghamJonesRootMaskPacking
import CunninghamJonesDiscriminantSize

/-! Reducibility in all positive degrees up to a growing cutoff, without a coprimality assumption. -/
namespace CunninghamChain.JonesFactorCounting
open Finset
open scoped Classical

noncomputable def failures (J T : ℕ) : Finset (ℕ×ℕ) :=
  (Icc 1 J).biUnion fun j => (exceptional j T).image (Prod.mk j)

theorem mem_failures {j t J T : ℕ} :
    (j,t)∈failures J T ↔ (1≤j ∧ j≤J) ∧ t≤T ∧ bad t j := by simp [failures,exceptional]

theorem initial_bound (j : ℕ) : initial j (precision j) ≤64*(j+2)^3 := by
  have lm := Nat.log_le_self 2 (3*(j+1))
  have a : precision j≤(2*j+1)*(2*(3*(j+1)+1))+1 := by unfold precision;gcongr
  have b := Nat.mul_le_mul_right (j+1) a
  unfold initial crossLoss
  nlinarith only [b]

theorem fixed_degree_count {j : ℕ} (hj : 0<j) (T : ℕ) :
    (exceptional j T).card ≤144*(Nat.log 2 T+1)*(j+2)^2*2^j := by
  let L := Nat.log 2 T+1
  have l : 1≤L := Nat.le_add_left 1 _
  have p := root_mask_count hj (sufficient_precision hj) T
  have h := initial_bound j
  have lin : j+2≤2*2^j := by have := j.lt_two_pow_self;omega
  have cubic := Nat.mul_le_mul_left ((j+2)^2) lin
  have first : initial j (precision j)≤128*L*(j+2)^2*2^j := by
    have paid := Nat.mul_le_mul_right (128*(j+2)^2*2^j) l
    nlinarith only [h,cubic,paid]
  have second : L*(8*(j+1))*(j+2)*2^(j+1)≤16*L*(j+2)^2*2^j := by
    rw [pow_succ]
    have x := Nat.mul_le_mul_right (16*L*(j+2)*2^j) (Nat.le_succ (j+1))
    nlinarith only [x]
  change (exceptional j T).card ≤ initial j (precision j)+L*(8*(j+1))*(j+2)*2^(j+1) at p
  change (exceptional j T).card≤144*L*(j+2)^2*2^j
  exact p.trans (by nlinarith only [first,second])

theorem logarithmic_degree_count (J T : ℕ) :
    (failures J T).card≤288*(Nat.log 2 T+1)*(J+2)^2*2^J := by
  let K := 144*(Nat.log 2 T+1)*(J+2)^2
  have one {j : ℕ} (mem : j∈Icc 1 J) : ((exceptional j T).image (Prod.mk j)).card≤K*2^j := by
    obtain ⟨jp,jl⟩ := mem_Icc.mp mem
    exact card_image_le.trans ((fixed_degree_count jp T).trans (by dsimp [K];gcongr))
  have bound := (card_biUnion_le (s:=Icc 1 J) (t:=fun j => (exceptional j T).image (Prod.mk j))).trans
    (sum_le_sum fun _ h => one h)
  rw [← mul_sum] at bound
  have sub : Icc 1 J ⊆ range (J+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
  have geom (n : ℕ) : (∑ k∈range n, 2^k)+1=2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,pow_succ];omega
  have ss : (∑ k∈Icc 1 J, 2^k)≤2^(J+1) :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans (by have := geom (J+1);omega)
  calc (failures J T).card ≤ K*2^(J+1) := bound.trans (Nat.mul_le_mul_left _ ss)
       _ = _ := by dsimp [K];rw [pow_succ];ring

#print axioms mem_failures
#print axioms fixed_degree_count
#print axioms logarithmic_degree_count
end CunninghamChain.JonesFactorCounting
