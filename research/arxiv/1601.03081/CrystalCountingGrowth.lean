import CrystalCountingDescent

/-! Bounds for the growing rows and the explicit cubic and parabolic families. -/

namespace Arxiv.«1601.03081».CrystalFrequency

def firstA (u : ℕ) := 2*u+5
def firstB (u : ℕ) := 2*u^2+8*u+7
def cubic (u : ℕ) := firstA u * firstB u
def value (q i : ℕ) := (2*row q i-1)*(2*row q (i+1)-1)

theorem cubic_crystal (u : ℕ) : IsCrystalWithComponents (cubic u) (firstA u) (firstB u) := by
  rw [isCrystalWithComponents_iff_sum_sq_dvd]
  refine ⟨?_, by dsimp [firstA]; omega, by dsimp [firstB]; omega, rfl, u+3, ?_⟩
  · unfold cubic firstA firstB
    exact Nat.odd_mul.mpr ⟨by exact ⟨u+2, by ring⟩, by exact ⟨u^2+4*u+3, by ring⟩⟩
  · unfold firstA firstB
    ring

theorem cubic_strict : StrictMono cubic := by
  apply strictMono_nat_of_lt_succ
  intro u
  dsimp [cubic,firstA,firstB]
  nlinarith

theorem cubic_upper (u : ℕ) : cubic u ≤ 35*(u+1)^3 := by
  dsimp [cubic,firstA,firstB]
  nlinarith

theorem small_row {q x y : ℕ} (hq : q<4) (hx : 2≤x) (hxy : x≤y)
    (e : OnRow q x y) : y≤4 := by
  unfold OnRow at e
  have q3 : (q : ℤ) ≤ 3 := by exact_mod_cast (show q≤3 by omega)
  have xx : (2:ℤ) ≤ x := by exact_mod_cast hx
  have yy : (x:ℤ) ≤ y := by exact_mod_cast hxy
  have aux : ((y:ℤ)-x)^2 + ((x:ℤ)-2)*((y:ℤ)-2) ≤ 3 := by
    nlinarith only [e, mul_nonneg (sub_nonneg.mpr q3)
      (show 0 ≤ (x:ℤ)*y by positivity)]
  have hh := mul_nonneg (show (0:ℤ)≤x-2 by omega) (show (0:ℤ)≤y-2 by omega)
  have gap : (y:ℤ)-x≤1 := by
    by_contra! h
    nlinarith [show (2:ℤ)≤y-x by omega, sq_nonneg ((y:ℤ)-x-2)]
  by_contra! bad
  have xa : (4:ℤ) ≤ x := by omega
  nlinarith [mul_nonneg (show (0:ℤ)≤x-4 by omega) (show (0:ℤ)≤y-2 by omega)]

theorem parabolic (i : ℕ) : row 4 i = (i+1)^2 := by
  induction i using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more i h0 h1 =>
    change 2*row 4 (i+1)+2-row 4 i=_
    rw [h0,h1]
    apply Nat.sub_eq_of_eq_add
    ring

theorem growth {q : ℕ} (hq : 5≤q) (i : ℕ) :
    0 < row q i ∧ (q-3)*row q i ≤ row q (i+1) := by
  obtain ⟨d,rfl⟩ : ∃ d, q=d+5 := ⟨q-5,by omega⟩
  induction i with
  | zero => simp [row]
  | succ i ih =>
    have pos : 0 < row (d+5) (i+1) := by
      have p := Nat.le_mul_of_pos_left (row (d+5) i) (show 0<d+5-3 by omega)
      omega
    refine ⟨pos, ?_⟩
    change _ ≤ (d+5-2)*row (d+5) (i+1)+2-row (d+5) i
    have mono := (Nat.le_mul_of_pos_left (row (d+5) i) (show 0<d+5-3 by omega)).trans ih.2
    rw [show d+5-2=(d+5-3)+1 by omega, Nat.add_mul, Nat.one_mul]
    omega

theorem power_bound {q : ℕ} (hq : 5≤q) (i : ℕ) : (q-3)^i ≤ row q i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, mul_comm]
    exact (Nat.mul_le_mul_left _ ih).trans (growth hq i).2

theorem row_sizes {q i : ℕ} (hq : 5≤q) (hi : 2≤ i) :
    (q-3)^5 ≤ value q i ∧ 2^i ≤ value q i := by
  let d := q-3
  have h2 : 2≤d := by dsimp [d]; omega
  have hsmall : d^i ≤ 2*row q i-1 := (power_bound hq i).trans (by have := (growth hq i).1; omega)
  have hlarge : d^(i+1) ≤ 2*row q (i+1)-1 :=
    (power_bound hq (i+1)).trans (by have := (growth hq (i+1)).1; omega)
  have bound := Nat.mul_le_mul hsmall hlarge
  rw [← pow_add] at bound
  constructor
  · exact (Nat.pow_le_pow_right (by omega : 0<d) (by omega : 5≤ i+(i+1))).trans bound
  · exact ((Nat.pow_le_pow_left h2 i).trans
      (Nat.pow_le_pow_right (by omega : 0<d) (by omega : i≤ i+(i+1)))).trans bound

#print axioms Arxiv.«1601.03081».CrystalFrequency.cubic_crystal
#print axioms Arxiv.«1601.03081».CrystalFrequency.cubic_strict
#print axioms Arxiv.«1601.03081».CrystalFrequency.cubic_upper
#print axioms Arxiv.«1601.03081».CrystalFrequency.small_row
#print axioms Arxiv.«1601.03081».CrystalFrequency.parabolic
#print axioms Arxiv.«1601.03081».CrystalFrequency.row_sizes

end Arxiv.«1601.03081».CrystalFrequency
