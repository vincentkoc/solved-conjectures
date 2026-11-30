import KeithDecimalWindowGrowth

/-! # The index band for a hit in a decimal Keith window -/

namespace KeithNumber.DecimalCounts

private theorem small_hit_impossible {d : ℕ} (hd : 128 ≤ d) :
    160*9*d*8^d < 10^d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have coeff : 160*9*(d+1)*8 ≤ 10*(160*9*d) := by omega
    calc
      _ = (160*9*(d+1)*8)*8^d := by rw [pow_succ]; ring
      _ ≤ (10*(160*9*d))*8^d := Nat.mul_le_mul_right _ coeff
      _ = 10*(160*9*d*8^d) := by ring
      _ < 10*10^d := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = _ := by rw [pow_succ']

private theorem doubling_cut (d : ℕ) (hd : 128 ≤ d) :
    16*10^d ≤ 2^(3*d+d/2) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hi : d<130
    · have cases : d=128 ∨ d=129 := by omega
      rcases cases with rfl | rfl <;> decide
    · let j := d-2
      have dj : d=j+2 := by dsimp [j]; omega
      have base := ih j (by dsimp [j]; omega) (by dsimp [j]; omega)
      have e : 3*d+d/2=(3*j+j/2)+7 := by omega
      calc
        16*10^d = (16*10^j)*100 := by rw [dj,pow_add]; ring
        _ ≤ (2^(3*j+j/2))*100 := Nat.mul_le_mul_right _ base
        _ ≤ (2^(3*j+j/2))*128 := Nat.mul_le_mul_left _ (by decide)
        _ = 2^(3*d+d/2) := by rw [e,pow_add _ (3*j+j/2) 7]; rfl

private theorem prefix_growth (w : List ℕ) {d : ℕ} (len : w.length=d)
    (large : 128≤d) (positive : 0<w.sum) :
    10^d ≤ (window w (3*d+d/2)).sum := by
  have nz : w ≠ [] := by intro h; simp [h] at len; omega
  have dp : 0<d := by omega
  have e0 : 2^(d-1) ≤ (window w d).sum := by
    exact (Nat.le_mul_of_pos_right _ positive).trans (sum_block w dp len.ge)
  have e1 := sum_block_from w nz d dp len.ge
  have e2 := sum_block_from w nz (d+d) dp len.ge
  have e3 := sum_block_from w nz (d+d+d) (j:=d/2) (by omega) (by omega)
  have lower : 2^(d/2-1)*(2^(d-1)*(2^(d-1)*2^(d-1))) ≤
      (window w (3*d+d/2)).sum := by
    apply le_trans _ (by simpa only [show d+d+d=3*d by omega] using e3)
    apply Nat.mul_le_mul_left
    apply le_trans _ (by simpa only [show d+d+d=3*d by omega] using e2)
    apply Nat.mul_le_mul_left
    exact (Nat.mul_le_mul_left _ e0).trans e1
  have powId : 16*(2^(d/2-1)*(2^(d-1)*(2^(d-1)*2^(d-1)))) = 2^(3*d+d/2) := by
    rw [show (16:ℕ)=2^4 by decide]
    simp only [←pow_add]
    congr 1 <;> omega
  have high := doubling_cut d large
  rw [←powId] at high
  exact (Nat.le_of_mul_le_mul_left high (by decide)).trans lower

theorem hit_band {w : List ℕ} {d m N : ℕ} (len : w.length=d) (large : 128≤d)
    (sum_bound : w.sum ≤ 9*d) (lo : 10^d ≤ 10*N) (hi : N < 10^d)
    (hit : (window w m).sum=N) :
    ∃ r : ℕ, m=3*d+4+r ∧ 2*(r+1)≤d ∧ 10^d ≤ 1440*d*8^d*2^r := by
  have up := sum_upper w m
  rw [hit] at up
  have upper := up.trans (Nat.mul_le_mul_left _ sum_bound)
  have pos : 0<w.sum := by
    by_contra! h
    have z : w.sum=0 := by omega
    rw [z,mul_zero] at up
    have : 0<10^d := pow_pos (by decide) _
    omega
  have late : m < 3*d+d/2 := by
    by_contra! early
    have b : 10^d ≤ (window w m).sum := (prefix_growth w len large pos).trans (sum_mono w early)
    omega
  have first : 3*d+4 < m := by
    by_contra! h
    have b := lo.trans (Nat.mul_le_mul_left 10 (upper.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) h))))
    rw [pow_add,show 2^(3*d)=(8:ℕ)^d by rw [pow_mul]; rfl] at b
    have a := small_hit_impossible large
    nlinarith only [a,b]
  let r := m-(3*d+4)
  have mr : m=3*d+4+r := by dsimp [r]; omega
  refine ⟨r,mr,by omega,?_⟩
  apply lo.trans
  have b := Nat.mul_le_mul_left 10 upper
  rw [mr,pow_add,pow_add,show 2^(3*d)=(8:ℕ)^d by rw [pow_mul]; rfl] at b
  nlinarith only [b]

end KeithNumber.DecimalCounts

#print axioms KeithNumber.DecimalCounts.hit_band
