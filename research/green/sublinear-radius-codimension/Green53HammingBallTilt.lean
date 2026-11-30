import Green53TailConstrainedArrays

/-! # An elementary exponential bound on a binary Hamming ball -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianQuotientThreshold
namespace Green53SyndromeRelationSampling
open scoped Classical
local notation "F" => ZMod 2

theorem weight_generating (s : ℕ) (x : ℝ) :
    ∑ w : Cube s,x^(hammingNorm w)=(1+x)^s := by
  classical
  let f (_ : Fin s) (b : F) : ℝ := if b=0 then 1 else x
  have two (g : F→ℝ) : ∑ b,g b=g 0+g 1 := Fin.sum_univ_two g
  have one (i : Fin s) : ∑ b,f i b=1+x := by rw [two]; simp [f]
  have prod (w : Cube s) : ∏ i,f i (w i)=x^(hammingNorm w) := by
    simp [f,hammingNorm,prod_ite]
  calc
    _ = ∑ w : Cube s,∏ i,f i (w i) := by simp only [prod]
    _ = ∏ i,∑ b,f i b := (Fintype.prod_sum f).symm
    _ = _ := by simp only [one,prod_const,card_univ,Fintype.card_fin]

theorem tilted_ball (s m a : ℕ) :
    ball_fraction s m≤2^(a*m)*(1+((2:ℝ)^a)⁻¹)^s/2^s := by
  classical
  let x : ℝ := ((2:ℝ)^a)⁻¹
  have hx : 0<x := by dsimp [x]; positivity
  have small : x≤1 := by dsimp [x]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let B := univ.filter fun w : Cube s => hammingNorm w≤ m
  have localw (w : Cube s) (hw : w∈B) : x^m≤x^(hammingNorm w) :=
    pow_le_pow_of_le_one hx.le small (mem_filter.mp hw).2
  have le : (B.card:ℝ)*x^m≤(1+x)^s := by
    rw [←weight_generating]
    calc
      _ = ∑ _∈B,x^m := by simp
      _ ≤ ∑ w∈B,x^(hammingNorm w) := sum_le_sum localw
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have count : (B.card:ℝ)≤(1+x)^s*2^(a*m) := by
    have h := mul_le_mul_of_nonneg_right le (show 0≤(2:ℝ)^(a*m) by positivity)
    simpa [x,pow_mul,inv_pow,mul_assoc] using h
  rw [ball_fraction,mass_finset _ B (by simp [B])]
  simp only [Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by simpa [x,mul_comm] using count) (by positivity)

theorem small_ball_bits {s h m : ℕ} (hh : 0<h) :
    ball_fraction s m≤(2:ℝ)^((h+1)*m+(s/h+1))/(2:ℝ)^s := by
  let x : ℝ := ((2:ℝ)^(h+1))⁻¹
  have hx : 0≤x := by dsimp [x]; positivity
  have le : (h:ℝ)*x≤1/2 := by
    dsimp [x]; rw [←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    have small : (h:ℝ)≤(2:ℝ)^h := by exact_mod_cast (Nat.lt_two_pow_self (n:=h)).le
    rw [pow_succ]; linarith only [small]
  have block : (1+x)^h≤2 := by
    have e := pow_le_pow_left₀ (by linarith : 0≤1+x) (by linarith only [Real.add_one_le_exp x] : 1+x≤Real.exp x) h
    rw [←Real.exp_nat_mul] at e
    apply e.trans
    rw [←Real.le_log_iff_exp_le (by norm_num)]
    linarith only [le,Real.log_two_gt_d9]
  have up : s≤h*(s/h+1) := by have := Nat.mod_add_div s h; have := Nat.mod_lt s hh; nlinarith
  have all := (pow_le_pow_right₀ (by linarith : 1≤1+x) up).trans
    (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) block _ : (1+x)^(h*(s/h+1))≤2^(s/h+1))
  apply (tilted_ball s m (h+1)).trans
  rw [pow_add (2:ℝ) ((h+1)*m) (s/h+1)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left all (show 0≤(2:ℝ)^((h+1)*m) by positivity)) (by positivity)

end Green53SyndromeRelationSampling

#print axioms Green53SyndromeRelationSampling.weight_generating
#print axioms Green53SyndromeRelationSampling.tilted_ball
#print axioms Green53SyndromeRelationSampling.small_ball_bits
