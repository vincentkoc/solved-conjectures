import Mathlib

/-! A uniform finite-band bound for the dimension-one weighted sieve. -/
namespace CunninghamChain.SemiprimeSuccessor
open Finset Real

noncomputable def bandCost (a : ℕ) : ℝ :=
  ∑ i ∈ Ico a (3*a), (3*(a:ℝ)-i)/(4*a-i-1)*log (((i:ℝ)+1)/i)

private theorem telescope (f : ℕ → ℝ) {a b : ℕ} (le : a ≤ b) :
    ∑ i ∈ Ico a b, (f (i+1)-f i) = f b-f a := by
  rw [sum_Ico_eq_sub _ le,sum_range_sub,sum_range_sub]
  ring

private theorem harmonic_band {a : ℕ} (pos : 0<a) :
    ∑ i ∈ Ico a (3*a), 1/(i:ℝ) ≤ log 3+1/(a:ℝ) := by
  let f := fun i : ℕ => log (i:ℝ)-1/(i:ℝ)
  have h : ∀ i∈Ico a (3*a), 1/(i:ℝ)≤f (i+1)-f i := by
    intro i hi
    have ip : (0:ℝ) < i := by exact_mod_cast pos.trans_le (mem_Ico.mp hi).1
    have jp : (0:ℝ) < i+1 := by positivity
    have bound := one_sub_inv_le_log_of_pos (div_pos jp ip)
    rw [log_div jp.ne' ip.ne'] at bound
    dsimp [f]
    push_cast
    have eq : 1-(((i:ℝ)+1)/i)⁻¹=1/(i+1) := by field_simp;ring
    linarith only [eq,bound]
  have upper := sum_le_sum h
  rw [telescope f (by omega)] at upper
  dsimp [f] at upper
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by exact_mod_cast pos.ne')] at upper
  have ap : (0:ℝ)<a := by exact_mod_cast pos
  linarith [show 0≤1/(3*(a:ℝ)) by positivity]

theorem band_cost_bound {a : ℕ} (pos : 0<a) :
    bandCost a ≤ ((2*(a:ℝ)+1)/(4*a-1))*(log 3+1/a) := by
  let H := Ico a (3*a)
  let g := fun i : ℕ => 1/(i:ℝ)
  let A : ℝ := (3*(a:ℝ))/(4*a-1)
  let B : ℝ := (a-1)/(4*a-1)
  have reflected : ∑ i ∈ H, g (4*a-1-i) = ∑ i ∈ H,g i := by
    dsimp only [H]
    rw [sum_Ico_reflect g a (by omega : 3*a≤(4*a-1)+1)]
    rw [show 4*a-1+1-3*a=a by omega,show 4*a-1+1-a=3*a by omega]
  have ap : (1:ℝ)≤a := by exact_mod_cast pos
  have cmp : bandCost a ≤ ∑ i ∈ H, (A*g i - B*g (4*a-1-i)) := by
    apply sum_le_sum
    intro i hi
    obtain ⟨lo,hi'⟩ := mem_Ico.mp hi
    have ip : (0:ℝ) < i := by exact_mod_cast pos.trans_le lo
    have il : (i:ℝ)<3*(a:ℝ) := by exact_mod_cast hi'
    have den : (0:ℝ)<4*a-i-1 := by linarith
    have lp := log_le_sub_one_of_pos (show (0:ℝ) < ((i:ℝ)+1)/i by positivity)
    have eq : ((i:ℝ)+1)/i-1=1/i := by field_simp;ring
    rw [eq] at lp
    refine (mul_le_mul_of_nonneg_left lp (div_nonneg (by linarith) den.le)).trans (le_of_eq ?_)
    have cast : ((4*a-1-i:ℕ):ℝ)=4*(a:ℝ)-1-i := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];push_cast;ring
    simp only [g,cast,A,B]
    rw [show 4*(a:ℝ)-1-i=4*a-i-1 by ring]
    set u : ℝ := 4*(a:ℝ)-1 with eu
    set v : ℝ := 4*(a:ℝ)-i-1 with ev
    have un : u≠0 := by dsimp [u];linarith
    have vn : v≠0 := den.ne'
    field_simp [ip.ne',un,vn]
    rw [eu,ev]
    ring
  rw [sum_sub_distrib,←mul_sum,←mul_sum,reflected,←sub_mul] at cmp
  have diff : A-B=(2*(a:ℝ)+1)/(4*a-1) := by dsimp [A,B];ring
  rw [diff] at cmp
  exact cmp.trans (mul_le_mul_of_nonneg_left (harmonic_band pos) (div_nonneg (by positivity) (by linarith)))

#print axioms band_cost_bound
end CunninghamChain.SemiprimeSuccessor
