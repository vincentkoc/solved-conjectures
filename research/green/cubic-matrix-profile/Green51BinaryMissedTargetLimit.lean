import Mathlib

/-! # a convergent diagonal recurrence for the binary missed-target law -/

open scoped Pointwise

open Filter
open scoped Topology

namespace Green51CubicMatrixProfile

noncomputable def missed : ℕ → ℕ → ℝ
  | 0, _ => 1
  | d+1, n => (missed d n + (2^n-2:ℕ)*missed d (n-1))/(2:ℝ)^n

theorem missed_unit (d n : ℕ) : 0 ≤ missed d n ∧ missed d n ≤ 1 := by
  induction d generalizing n with
  | zero => simp [missed]
  | succ d ih =>
    obtain ⟨x0,x1⟩ := ih n
    obtain ⟨y0,y1⟩ := ih (n-1)
    have base : 1 ≤ 2^n := Nat.one_le_two_pow
    have cap : 1 + (2^n-2:ℕ) ≤ 2^n := by omega
    have hr : 1+((2^n-2:ℕ):ℝ) ≤ (2:ℝ)^n := by exact_mod_cast cap
    rw [missed]
    constructor
    · exact div_nonneg (add_nonneg x0 (mul_nonneg (by positivity) y0)) (by positivity)
    · rw [div_le_one (by positivity)]
      calc
        _ ≤ 1+((2^n-2:ℕ):ℝ)*1 := add_le_add x1 (mul_le_mul_of_nonneg_left y1 (by positivity))
        _ ≤ _ := by simpa using hr

theorem missed_step (d n : ℕ) :
    |missed (d+1) (n+1)-missed d n| ≤ (1/2:ℝ)^n := by
  have hpow : 2 ≤ 2^(n+1) := by rw [pow_succ];have := Nat.one_le_two_pow (n := n); omega
  have pp : 0 < (2:ℝ)^(n+1) := by positivity
  have eq : missed (d+1) (n+1)-missed d n =
      (missed d (n+1)-2*missed d n)/(2:ℝ)^(n+1) := by
    rw [missed,Nat.add_sub_cancel,Nat.cast_sub hpow,Nat.cast_pow]
    push_cast
    field_simp
    <;> ring
  rw [eq,abs_div,abs_of_pos pp,div_le_iff₀ pp]
  have two : (1/2:ℝ)^n*2^(n+1)=2 := by rw [one_div_pow,pow_succ];field_simp
  rw [two,abs_le]
  obtain ⟨x0,x1⟩ := missed_unit d (n+1)
  obtain ⟨y0,y1⟩ := missed_unit d n
  constructor <;> linarith

theorem diagonal_limit (d n : ℕ) :
    ∃ x : ℝ, Tendsto (fun j => missed (d+j) (n+j)) atTop (𝓝 x) ∧
      ∀ j : ℕ, |missed (d+j) (n+j)-x| ≤ 2*(1/2:ℝ)^(n+j) := by
  let f (j : ℕ) := missed (d+j) (n+j)
  have next (j : ℕ) : dist (f j) (f (j+1)) ≤ (1/2:ℝ)^n*(1/2:ℝ)^j := by
    rw [dist_comm,Real.dist_eq,←pow_add]
    simpa only [f,←Nat.add_assoc] using missed_step (d+j) (n+j)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ (by norm_num : (1/2:ℝ)<1) next)
  refine ⟨x,hx,?_⟩
  intro j
  have b := dist_le_of_le_geometric_of_tendsto (1/2:ℝ) ((1/2:ℝ)^n) (by norm_num) next hx j
  rw [Real.dist_eq] at b
  convert b using 1 <;> rw [pow_add] <;> ring

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.missed
#print axioms Green51CubicMatrixProfile.missed_unit
#print axioms Green51CubicMatrixProfile.missed_step
#print axioms Green51CubicMatrixProfile.diagonal_limit
