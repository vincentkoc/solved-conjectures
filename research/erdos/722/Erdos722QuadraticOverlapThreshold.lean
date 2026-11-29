import Erdos722QuadraticMatchingBudget

/-! # Explicit overlap threshold and packing exponent on the quadratic orders -/
namespace Erdos722.BlockRefinements
open Real
noncomputable section

def quadraticOverlap (d : ℕ) : ℝ := 4096*d/(4^d:ℕ)^2

theorem quadraticOverlap_le_one (d : ℕ) (hd : 5≤d) : quadraticOverlap d≤1 := by
  have budget : 4096*d≤(4^d)^2 := by
    induction d,hd using Nat.le_induction with
    | base => decide
    | succ d hd ih =>
      rw [pow_succ (n:=d),mul_pow]
      omega
  unfold quadraticOverlap
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast budget

theorem matching_threshold {q d : ℕ} (hq : 64≤q) (M : Model (Fin (q^2+1)) 3 5 (q+1)) :
    ((2*(5*(q^2/12)+1):ℕ):ℝ)*(32*d*q^2:ℕ)≤
      (4096*d/(q:ℝ)^2)*((M.master.card:ℝ)*M.pattern.card) := by
  have total := quadratic_total (by omega : 4≤q) M
  have pos : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  have qp : 0<(q:ℝ)^2 := by positivity
  have four : (2:ℝ)≤(q:ℝ)^4 := by
    exact_mod_cast (show 2≤q^4 by have z := Nat.pow_le_pow_left (by omega : 2≤q) 4;omega)
  have half := mul_le_mul_of_nonneg_right four qp.le
  let N : ℝ := (M.master.card:ℝ)*M.pattern.card
  have nlarge : (q:ℝ)^6≤120*N := by dsimp [N];linarith only [total,half]
  have palette : ((2*(5*(q^2/12)+1):ℕ):ℝ)≤(q:ℝ)^2 := by exact_mod_cast square_colours q (by omega)
  have cost := mul_le_mul_of_nonneg_right palette (by positivity : (0:ℝ)≤((32*d*q^2:ℕ):ℝ))
  push_cast at cost ⊢
  rw [div_mul_eq_mul_div,le_div_iff₀ qp]
  have lhs := mul_le_mul_of_nonneg_right cost qp.le
  have cover := mul_le_mul_of_nonneg_left nlarge (by positivity : (0:ℝ)≤32*d)
  have extra : 0≤(d:ℝ)*N := mul_nonneg (Nat.cast_nonneg _) (by dsimp [N];positivity)
  dsimp only [N] at cover extra
  linarith only [lhs,cover,extra]

theorem quadratic_exponent_room {d q : ℕ} (d5 : 5≤d) (q2 : 2≤q) :
    d*q^2+((4*d+1)*(q^2+1)+4*d+64*q^2)≤32*d*q^2 := by
  have q4 : 4≤q^2 := by simpa only [pow_two] using Nat.mul_le_mul q2 q2
  have perm := Nat.mul_le_mul (by omega : 4*d+1≤5*d) (by omega : q^2+1≤2*q^2)
  have alph := Nat.mul_le_mul_left d q4
  have rate := Nat.mul_le_mul_right (q^2) (by omega : 64≤13*d)
  nlinarith only [perm,alph,rate,Nat.zero_le (d*q^2)]

#print axioms quadraticOverlap_le_one
#print axioms matching_threshold
#print axioms quadratic_exponent_room
end
end Erdos722.BlockRefinements
