import ThetaHardyRotationBlock

/-! Split a rotation prefix into blocks of an approximant denominator and a strictly smaller remainder. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyRotationPeeling
open ThetaHardyRotationBlock

def approximates (α : ℝ) (N : ℕ) (q : ℚ) : Prop :=
  q.den≤N ∧ |α-(q:ℝ)|≤1/(((N:ℝ)+1)*q.den)

lemma exists_approx (α : ℝ) {N : ℕ} (n : 0<N) : ∃ q : ℚ,approximates α N q := by
  obtain ⟨q,h,d⟩ := Real.exists_rat_abs_sub_le_and_den_le α n
  exact ⟨q,d,h⟩

lemma localBlock {α : ℝ} {N : ℕ} {q : ℚ} (h : approximates α N q) (x : ℝ) :
    |block α x q.den|≤6 := by
  apply bounded
  have d : 0<(q.den:ℝ) := Nat.cast_pos.mpr q.den_pos
  have np : 0<(N:ℝ)+1 := by positivity
  rw [←le_div_iff₀ d]
  apply h.2.trans
  rw [div_div,one_div_le_one_div (by positivity) (by positivity)]
  have k : (q.den:ℝ)≤N := by exact_mod_cast h.1
  nlinarith only [mul_le_mul_of_nonneg_right k d.le,d.le]

lemma split (α x : ℝ) (m n : ℕ) :
    block α x (m+n)=block α x m+block α (x+m*α) n := by
  unfold block
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  congr 1
  push_cast
  ring

lemma multiples {α : ℝ} {N : ℕ} {q : ℚ} (h : approximates α N q) (k : ℕ) (x : ℝ) :
    |block α x (q.den*k)|≤6*(k:ℤ) := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [Nat.mul_succ,split]
    apply (abs_add_le ..).trans
    have e := add_le_add ih (localBlock h (x+(q.den*k:ℕ)*α))
    push_cast at e ⊢
    linarith only [e]

theorem peel {α : ℝ} {N : ℕ} {q : ℚ} (h : approximates α N q) (x : ℝ) :
    |block α x N|≤6*(N/q.den:ℕ)+|block α (x+(q.den*(N/q.den):ℕ)*α) (N%q.den)| := by
  have cut : q.den*(N/q.den)+N%q.den=N := Nat.div_add_mod ..
  have e := split α x (q.den*(N/q.den)) (N%q.den)
  rw [cut] at e
  rw [e]
  exact (abs_add_le ..).trans (add_le_add_left (multiples h _ x) _)

lemma budget {N b : ℕ} (bpos : 0<b) (h : b≤N) :
    0<N/b ∧ N%b<N ∧ 2*(N%b)≤N ∧ (N/b)*(N%b+1)≤N := by
  let r := N%b
  let k := N/b
  have exactN : b*k+r=N := Nat.div_add_mod ..
  have pos : 0<k := Nat.div_pos h bpos
  have small : r<b := Nat.mod_lt N bpos
  have q := Nat.mul_le_mul_left k (show r+1≤b by omega)
  have cover := Nat.le_mul_of_pos_right b pos
  change 0<k ∧ r<N ∧ 2*r≤N ∧ k*(r+1)≤N
  rw [Nat.mul_comm k b] at q
  omega

end Arxiv.«2501.03234».ThetaHardyRotationPeeling
#print axioms Arxiv.«2501.03234».ThetaHardyRotationPeeling.peel
#print axioms Arxiv.«2501.03234».ThetaHardyRotationPeeling.budget
