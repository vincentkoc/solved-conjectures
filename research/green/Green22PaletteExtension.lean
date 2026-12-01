import Green22AvoidingBlock

/-! # A finite interval colouring certificate for the sum-product threshold -/

open Green22AvoidingBlock Green22QuantitativeCharacters Green22CharacterHeight

namespace Green22PaletteExtension

def startExponent (B : ℕ) := 100000*(2*B+1)^4 + B + 8

def start (B : ℕ) := 2^(startExponent B)

theorem start_large (B : ℕ) : 256*(B:ℝ)*height (2*B) ≤ start B := by
  have hb : (B:ℝ) ≤ 2^B := by exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n:=B))
  calc
    _ ≤ (256*(2:ℝ)^B) * 2^(100000*(2*B+1)^4) :=
      mul_le_mul (by linarith) (height_le _) (by unfold height; positivity) (by positivity)
    _ = _ := by
      unfold start startExponent
      push_cast
      rw [pow_add (2:ℝ) _ 8, pow_add (2:ℝ) _ B]
      ring

def initial (n : ℕ) := Nat.log 2 (n^2)

theorem initial_lt {n B : ℕ} (hn : 0 < n) (h : n < start B) : initial n < 2*startExponent B := by
  apply Nat.log_lt_of_lt_pow (by positivity)
  calc
    n^2 < (start B)^2 := Nat.pow_lt_pow_left h (by decide)
    _ = _ := by simp [start,←pow_mul,Nat.mul_comm]

theorem initial_avoids {x y : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) :
    initial (x+y) ≠ initial (x*y) := by
  have h1 : 3*(x+y) ≤ 2*(x*y) := by
    nlinarith [Nat.mul_le_mul_left y hx, Nat.mul_le_mul_left x hy]
  have h2 := Nat.pow_le_pow_left h1 2
  have h3 : (x+y)^2*2 ≤ (x*y)^2 := by nlinarith only [h2]
  have hlog := Nat.log_mono_right (b:=2) h3
  rw [Nat.log_mul_base (by decide) (by positivity : (x+y)^2 ≠ 0)] at hlog
  unfold initial
  omega

def budget (B k : ℕ) := 2*startExponent B + k * palette (2*B)

noncomputable def colouring (B : ℕ) : ℕ → ℕ → ℕ
  | 0,n => initial n
  | k+1,n => if n < start B * B^k then colouring B k n else budget B k + label (2*B) n

theorem colouring_bound {B k n : ℕ} (hn : 0 < n) (h : n < start B * B^k) :
    colouring B k n < budget B k := by
  induction k with
  | zero => simpa [colouring,budget] using initial_lt hn (by simpa using h)
  | succ k ih =>
    rw [colouring]
    split
    next ho =>
      have := ih ho
      simp only [budget,Nat.succ_mul] at *
      omega
    next =>
      have := label_lt (2*B) n
      simp only [budget,Nat.succ_mul] at *
      omega

theorem colouring_avoids {B : ℕ} (hB : 0 < B) (k : ℕ) {x y : ℕ}
    (hy : 3 ≤ y) (hyx : y ≤ x)
    (hs : x+y < start B * B^k) (hp : x*y < start B * B^k) :
    colouring B k (x+y) ≠ colouring B k (x*y) := by
  induction k with
  | zero => exact initial_avoids (hy.trans hyx) hy
  | succ k ih =>
    rw [colouring,colouring]
    have hp0 : 0 < x*y := Nat.mul_pos (by omega) (by omega)
    have hs0 : 0 < x+y := by omega
    split
    next hso =>
      split
      next hpo => exact ih hso hpo
      next => have := colouring_bound hs0 hso; omega
    next hsn =>
      split
      next hpo => have := colouring_bound hp0 hpo; omega
      next =>
        apply mt Nat.add_left_cancel
        apply avoid_block (X:=start B * B^k) (by omega) (by omega) hyx (by omega)
        · simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hp
        · apply (start_large B).trans
          exact_mod_cast Nat.le_mul_of_pos_right (start B) (pow_pos hB k)

#print axioms colouring_avoids
#print axioms colouring_bound
end Green22PaletteExtension
