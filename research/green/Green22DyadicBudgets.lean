import Green22PaletteExtension

/-! # Choosing the block widths and number of colours at every large budget -/

open Green22AvoidingBlock Green22PaletteExtension

namespace Green22DyadicBudgets

def width (r : ℕ) := Nat.log 2 r / 8

def base (r : ℕ) := 2^(width r)

def blockCount (r : ℕ) := r / (2 * palette (2*base r))

theorem palette_pow (b : ℕ) : palette (2*2^b) = 25*(4+Nat.log 2 (b+1)) := by
  have h1 : Nat.log 2 (2*2^b) = b+1 := by
    rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by positivity), Nat.log_pow (by decide)]
  have h2 : Nat.log 2 (2*(b+1)) = Nat.log 2 (b+1)+1 := by
    rw [Nat.mul_comm,Nat.log_mul_base (by decide) (by omega)]
  simp only [palette,h1,h2]
  omega

theorem initial_budget {B : ℕ} (hB : 0 < B) : 2*startExponent B ≤ 20000000 * B^4 := by
  have h1 := Nat.pow_le_pow_left (show 2*B+1 ≤ 3*B by omega) 4
  have h2 : B ≤ B^4 := Nat.le_pow (by decide)
  unfold startExponent
  nlinarith only [h1,h2,hB]

theorem costs (r : ℕ) (hr : 2^128 ≤ r) :
    budget (base r) (blockCount r) ≤ r ∧
      1 ≤ blockCount r ∧ r ≤ 4 * palette (2*base r) * blockCount r ∧
      Nat.log 2 r + 1 ≤ 16 * width r := by
  let L := Nat.log 2 r
  let b := width r
  let B := base r
  let P := palette (2*B)
  have hL : 128 ≤ L := Nat.le_log_of_pow_le (by decide) hr
  have hB : 0 < B := by dsimp [B,base]; positivity
  have hr0 : r ≠ 0 := by omega
  have hpow := Nat.pow_log_le_self 2 hr0
  have hdiff : 26+b*4 ≤ L := by dsimp [b,width,L] at *; omega
  have hsize : 40000000 * B^4 ≤ r := by
    calc
      _ ≤ 2^26 * (2^b)^4 := Nat.mul_le_mul_right _ (by decide)
      _ = 2^(26+b*4) := by rw [pow_add,pow_mul]
      _ ≤ 2^L := Nat.pow_le_pow_right (by decide) hdiff
      _ ≤ _ := hpow
  have hi := initial_budget hB
  have hP : 0 < P := by dsimp [P,palette]; positivity
  have hbpow : b+1 ≤ B := Nat.lt_two_pow_self
  have hpl : P ≤ 25*(4 + (b+1)) := by
    dsimp only [P,B,base]
    rw [palette_pow]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.log_le_self _ _) _)
  have hB4 : B ≤ B^4 := Nat.le_pow (by decide)
  have hpr : 2*P ≤ r := by omega
  have hk : 1 ≤ blockCount r := (Nat.le_div_iff_mul_le (show 0 < 2*P by omega)).2 (by simpa using hpr)
  have hd : blockCount r * (2*P) ≤ r := Nat.div_mul_le_self _ _
  have hu : r < (blockCount r + 1)*(2*P) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*P)).1 (Nat.lt_succ_self _)
  refine ⟨?_,hk,?_,?_⟩
  · change 2*startExponent B + blockCount r*P ≤ r
    nlinarith only [hi,hsize,hd]
  · change r ≤ 4*P*blockCount r
    nlinarith [Nat.mul_le_mul_left P hk]
  · change L+1 ≤ 16*(L/8)
    omega

#print axioms costs
end Green22DyadicBudgets
