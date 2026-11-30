import Green51RepeatedOutputBins
import Mathlib.Tactic

/-! # A lower bound for the common occupancy mass -/

open scoped Pointwise

namespace Green51PopularGraphDimensions

theorem single_probability {q : ℝ} (hq : 1≤q) (d : ℕ) :
    (d:ℝ)≤(q+d)*(1-(1-1/q)^d) := by
  have qpos : 0<q := by linarith
  have a : 0≤1-1/q := by rw [sub_nonneg,div_le_one qpos];exact hq
  have small : (1-1/q)*(1+1/q)≤1 := by nlinarith [sq_nonneg (1/q)]
  have e := pow_le_pow_left₀ (mul_nonneg a (by positivity)) small d
  rw [mul_pow,one_pow] at e
  have bern := one_add_mul_le_pow (a:=(1/q)) (by linarith [show (0:ℝ)≤1/q by positivity] : -(2:ℝ)≤1/q) d
  have bound := (mul_le_mul_of_nonneg_left bern (pow_nonneg a d)).trans e
  have eq : q*(1+(d:ℝ)*(1/q))=q+d := by field_simp
  have v : (1-1/q)^d*(q+d)≤q := calc
    _ = (1-1/q)^d*(q*(1+(d:ℝ)*(1/q))) := by rw [eq]
    _ = q*((1-1/q)^d*(1+(d:ℝ)*(1/q))) := by ring
    _ ≤ q*1 := mul_le_mul_of_nonneg_left bound qpos.le
    _ = q := mul_one _
  nlinarith only [v]

theorem hit_budget {q d h : ℕ} (hq : 1≤q) (dp : 0<d) (enough : q≤2*h*d) :
    q^d≤(2*h+1)*(q^d-(q-1)^d) := by
  have r := single_probability (q:=(q:ℝ)) (by exact_mod_cast hq) d
  have qp : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  have eq : 1-1/(q:ℝ)=((q-1:ℕ):ℝ)/q := by rw [Nat.cast_sub hq,Nat.cast_one];field_simp
  rw [eq,div_pow] at r
  let a := q^d
  let b := (q-1)^d
  have sub : b≤a := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  have n : d*a≤(q+d)*(a-b) := by
    have p : (0:ℝ)<(q:ℝ)^d := pow_pos qp _
    have v := mul_le_mul_of_nonneg_right r p.le
    have cancel : (1-((q-1:ℕ):ℝ)^d/(q:ℝ)^d)*(q:ℝ)^d=(q:ℝ)^d-((q-1:ℕ):ℝ)^d := by field_simp
    rw [mul_assoc,cancel] at v
    exact_mod_cast (show (d:ℝ)*(a:ℝ)≤((q:ℝ)+d)*((a-b:ℕ):ℝ) by
      rw [Nat.cast_sub sub];dsimp [a,b];push_cast;exact v)
  have z := n.trans (Nat.mul_le_mul_right (a-b) (Nat.add_le_add_right enough d))
  apply Nat.le_of_mul_le_mul_left _ dp
  calc
    d*a ≤ (2*h*d+d)*(a-b) := z
    _ = d*((2*h+1)*(a-b)) := by ring

theorem block_budget (j m d : ℕ) (dp : 0<d) (enough : 2^m≤2*(2^j)*d) :
    let Q := 2^m
    let H := 2^j
    (Q^d)^H ≤ 2^((j+2)*H)*(Q^d-(Q-1)^d)^H := by
  dsimp only
  have v := hit_budget (show 1≤(2:ℕ)^m from Nat.two_pow_pos m) dp enough
  have k : 2*(2:ℕ)^j+1≤2^(j+2) := by rw [pow_add];have := Nat.two_pow_pos j;omega
  have M := Nat.pow_le_pow_left (v.trans (Nat.mul_le_mul_right _ k)) (2^j)
  simpa [mul_pow,←pow_mul] using M

end Green51PopularGraphDimensions

#print axioms Green51PopularGraphDimensions.single_probability
#print axioms Green51PopularGraphDimensions.hit_budget
#print axioms Green51PopularGraphDimensions.block_budget
