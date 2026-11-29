import Green51CircuitPopularityBudget

/-! # Distance of dyadic coset counts from integer loads in three times a power of two dimensions -/

open scoped Pointwise

open Finset
namespace Green51CircuitQuantization

theorem power_ne_three (t b : ℕ) : 2^t≠3*b := by
  intro eq
  have dvd : 3∣2^t := ⟨b,eq⟩
  exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow dvd)

theorem distance_of_ne {a b : ℕ} (h : a≠b) : 1≤|(a:ℝ)-b| := by
  rcases lt_or_gt_of_ne h with lo|hi
  · have hh : (a:ℝ)+1≤b := by exact_mod_cast lo
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hh : (b:ℝ)+1≤a := by exact_mod_cast hi
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem power_phase (d t b : ℕ) (ht : d≤t) :
    (2:ℝ)^d ≤ |3*(2:ℝ)^d*b-(2:ℝ)^t| := by
  have gap := distance_of_ne (Ne.symm (power_ne_three (t-d) b))
  have eq : (2:ℝ)^t=(2:ℝ)^d*2^(t-d) := by rw [←pow_add,Nat.add_sub_of_le ht]
  rw [eq,show 3*(2:ℝ)^d*b-2^d*2^(t-d)=2^d*(3*b-2^(t-d)) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤(2:ℝ)^d)]
  push_cast at gap
  exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left gap (by positivity : 0≤(2:ℝ)^d))

theorem shifted_phase {g u Q : ℝ} (hu : 0<u) (q0 : 0≤Q) (big : 2*u≤g)
    (slow : |3*u-g| * Q≤u^2/2) (b : ℝ) (phase : u≤|3*u*b-Q|) : u/2≤|g*b-Q| := by
  have g0 : 0≤g := by linarith
  have z : g*(3*u*b-Q)=3*u*(g*b-Q)+(3*u-g)*Q := by ring
  have tri := abs_add_le (3*u*(g*b-Q)) ((3*u-g)*Q)
  rw [←z,abs_mul,abs_of_nonneg g0] at tri
  rw [abs_mul,abs_mul (3*u-g),abs_of_nonneg (show 0≤3*u by linarith),abs_of_nonneg q0] at tri
  have low := mul_le_mul_of_nonneg_left phase g0
  have two := mul_le_mul_of_nonneg_right big hu.le
  by_contra! sm
  have scaled := mul_lt_mul_of_pos_left sm hu
  nlinarith only [tri,low,two,scaled,slow]

theorem small_phase {g Q : ℝ} (hq : 0≤Q) (large : 2*Q≤g) (b : ℕ) :
    Q≤|g*b-Q| := by
  cases b with
  | zero => simp [abs_of_nonneg hq]
  | succ b =>
    have k : (1:ℝ)≤(b+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le b)
    have mul := mul_le_mul_of_nonneg_left k (by linarith : 0≤g)
    rw [abs_of_nonneg (by linarith)]
    linarith

end Green51CircuitQuantization

#print axioms Green51CircuitQuantization.power_ne_three
#print axioms Green51CircuitQuantization.distance_of_ne
#print axioms Green51CircuitQuantization.power_phase
#print axioms Green51CircuitQuantization.shifted_phase
#print axioms Green51CircuitQuantization.small_phase
