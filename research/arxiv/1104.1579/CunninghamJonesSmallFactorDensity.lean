import CunninghamJonesSmallFactorCounts

/-! A logarithmic saving for the number of Jones degrees admitting a bounded-degree factor. -/
namespace CunninghamChain.JonesSlope

private theorem budget {D B n : ℕ} (dp : 0<D) (small : 4*D*B≤n)
    (large : 8*D+8≤n) : B*tailBound D B ≤ 2^n := by
  have dsmall : D≤2^D := (Nat.lt_pow_self (by decide : 1<2) (n:=D)).le
  have bsmall : B≤2^(B*D) := (Nat.lt_pow_self (by decide : 1<2) (n:=B)).le.trans
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_mul_of_pos_right B dp))
  have offset : 3*D+2≤2^(D+2) := by
    rw [pow_add]
    have := Nat.lt_pow_self (by decide : 1<2) (n:=D)
    omega
  have ex : B*D+D+(B+1)*D+(D+2)≤n := by
    rw [Nat.add_mul,Nat.one_mul]
    have sm : 4*(B*D)≤n := by simpa only [mul_comm,mul_assoc,mul_left_comm] using small
    omega
  calc
    B*tailBound D B = B*D*2^((B+1)*D)*(3*D+2) := by unfold tailBound;ring
    _ ≤ 2^(B*D)*2^D*2^((B+1)*D)*2^(D+2) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul bsmall dsmall)) offset
    _ = 2^(B*D+D+(B+1)*D+(D+2)) := by simp only [pow_add]
    _ ≤ 2^n := Nat.pow_le_pow_right (by decide : 0<2) ex

/-- This counts all positive degree indices, with no upper cutoff on the original problem.
For each odd parameter t and positive D, the count is at most 16 D t / floor(log₂ t)
as soon as floor(log₂ t) ≥ 8 D + 8. -/
theorem logarithmic_count {D t : ℕ} (dp : 0<D) (ht : 3≤t) (ot : Odd t)
    (large : 8*D+8≤Nat.log 2 t) :
    Nat.log 2 t*(badDegrees D t).card ≤ 16*D*t := by
  let n := Nat.log 2 t
  let B := n/(4*D)
  have fd : 0<4*D := by omega
  have bp : 0<B := Nat.div_pos (by dsimp [n];omega) fd
  have lo : 4*D*B≤n := Nat.mul_div_le n (4*D)
  have up : n<4*D*(B+1) := Nat.lt_mul_div_succ n fd
  have peak := budget dp lo large
  have powt : 2^n≤t := Nat.pow_log_le_self 2 (by omega : t≠0)
  have count := all_degree_count D bp ht ot
  have scale : B*(badDegrees D t).card ≤ 2*t := by
    have x := Nat.mul_le_mul_left B count
    rw [Nat.mul_add] at x
    have l : B*(t/B)≤t := Nat.mul_div_le t B
    omega
  have nB : n≤8*D*B := by
    have b : B+1≤2*B := by omega
    have v := Nat.mul_le_mul_left (4*D) b
    exact up.le.trans (v.trans_eq (by ring))
  change n*(badDegrees D t).card ≤ _
  calc
    _ ≤ (8*D*B)*(badDegrees D t).card := Nat.mul_le_mul_right _ nB
    _ = 8*D*(B*(badDegrees D t).card) := by ring
    _ ≤ 8*D*(2*t) := Nat.mul_le_mul_left _ scale
    _ = _ := by ring

#print axioms logarithmic_count
end CunninghamChain.JonesSlope
