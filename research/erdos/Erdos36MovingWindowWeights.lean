import FormalConjectures.ErdosProblems.«36»

/-! Translating a uniformly weighted integer interval by r steps loses at
most r points on either side. The bound is independent of the variation
of the underlying two-colouring. -/

open Finset

namespace Erdos36MovingWindowWeights

def bit (A : Finset ℤ) (x : ℤ) : ℝ := if x∈A then 1 else 0

def count (A : Finset ℤ) (x : ℤ) (s : ℕ) : ℝ := ∑ a∈range s,bit A (x+a)

noncomputable def weight (A : Finset ℤ) (x : ℤ) (s : ℕ) : ℝ := count A x s / s

theorem bit_mem (A : Finset ℤ) (x : ℤ) : bit A x∈Set.Icc (0:ℝ) 1 := by
  unfold bit
  split <;> norm_num

theorem count_mem (A : Finset ℤ) (x : ℤ) (s : ℕ) : count A x s∈Set.Icc (0:ℝ) s := by
  constructor
  · exact sum_nonneg fun a _ => (bit_mem _ _).1
  · simpa only [count,sum_const,card_range,nsmul_eq_mul,mul_one] using
      sum_le_sum (s:=range s) (f:=fun a : ℕ => bit A (x+a)) (g:=fun _ => (1:ℝ))
        (fun a _ => (bit_mem A (x+a)).2)

theorem weight_mem (A : Finset ℤ) (x : ℤ) (s : ℕ) : weight A x s∈Set.Icc (0:ℝ) 1 := by
  obtain rfl | hs := Nat.eq_zero_or_pos s
  · simp [weight]
  · have pos : (0:ℝ)<s := by exact_mod_cast hs
    exact ⟨div_nonneg (count_mem _ _ _).1 pos.le,(div_le_iff₀ pos).mpr
      (by simpa using (count_mem A x s).2)⟩

theorem count_append (A : Finset ℤ) (x : ℤ) (s r : ℕ) :
    count A x (s+r)=count A x s+count A (x+s) r := by
  simp only [count,sum_range_add,Nat.cast_add,add_assoc]

theorem count_shift (A : Finset ℤ) (x : ℤ) (s r : ℕ) :
    count A x s ≤ count A (x+r) s+r := by
  have h := count_append A x s r
  rw [Nat.add_comm s r,count_append] at h
  linarith [(count_mem A x r).2,(count_mem A (x+s) r).1]

theorem weight_shift (A : Finset ℤ) (x : ℤ) {L K : ℕ} (hL : 0<L) (hK : 0<K) {r : ℕ} (hr : r≤L) :
    weight A x (K*L) ≤ weight A (x+r) (K*L)+(K:ℝ)⁻¹ := by
  have h := count_shift A x (K*L) r
  have lr : (r:ℝ)≤L := by exact_mod_cast hr
  have l0 : (0:ℝ)<L := by exact_mod_cast hL
  have k0 : (0:ℝ)<K := by exact_mod_cast hK
  simp only [weight,Nat.cast_mul]
  rw [div_le_iff₀ (mul_pos k0 l0),add_mul,div_mul_cancel₀ _ (mul_pos k0 l0).ne',
    ←mul_assoc,inv_mul_cancel₀ k0.ne',one_mul]
  linarith

theorem pair_shift (A B : Finset ℤ) (x y : ℤ) {L K : ℕ} (hL : 0<L) (hK : 0<K)
    {r : ℕ} (hr : r≤L) :
    weight A x (K*L)*weight B y (K*L) ≤
      weight A (x+r) (K*L)*weight B (y+r) (K*L)+2*(K:ℝ)⁻¹ := by
  let a := weight A x (K*L)
  let b := weight B y (K*L)
  let a' := weight A (x+r) (K*L)
  let b' := weight B (y+r) (K*L)
  have e : 0≤(K:ℝ)⁻¹ := by positivity
  have h₁ : a*b≤(a'+(K:ℝ)⁻¹)*b := mul_le_mul_of_nonneg_right
    (weight_shift A x hL hK hr) (weight_mem _ _ _).1
  have h₂ : a'*b≤a'*(b'+(K:ℝ)⁻¹) := mul_le_mul_of_nonneg_left
    (weight_shift B y hL hK hr) (weight_mem _ _ _).1
  have hb : b ≤ 1 := (weight_mem _ _ _).2
  have ha : a' ≤ 1 := (weight_mem _ _ _).2
  change a*b ≤ a'*b'+2*(K:ℝ)⁻¹
  nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left hb e,mul_le_mul_of_nonneg_left ha e]

end Erdos36MovingWindowWeights
