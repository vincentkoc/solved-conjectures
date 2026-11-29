import Green51DownwardCriticalCodimension

/-! # Worst affine dimensions at the half-density scale -/

open Finset Filter Real Green53ParityThreshold Green51HammingCapacity Green51DownwardDiameter
open scoped Classical Pointwise Topology
namespace Green51MiddleMass

/-- The parity-adjusted model at `d ≥ 2` stays strictly on the same side of its limiting coefficient. -/
theorem finite_ceiling {n d : ℕ} (pos : 2 ≤ d) (fits : d < n) :
    √(n:ℝ) * deficit n d < (d:ℝ)/√(2 * π) := by
  let r := (n - d - 1)/2
  let m := 2 * r + d + 1
  have lo : m ≤ n := by dsimp [m, r];omega
  have hi : n ≤ m + 1 := by dsimp [m, r];omega
  rw [deficit_model (n:=n) (r:=r) (d:=d) (m:=m) rfl lo hi]
  have bound := ball_mass (n:=m) (r:=r) (d:=d) rfl pos
  have le : loss m r ≤ d * central (m + 1) := by unfold loss;linarith only [bound]
  have c := (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (by exact_mod_cast hi : (n:ℝ) ≤ (m + 1:ℕ))) (central_pos _).le).trans_lt (central_sqrt (m + 1))
  calc
    _ ≤ √(n:ℝ) * (d * central (m + 1)) := mul_le_mul_of_nonneg_left le (sqrt_nonneg _)
    _ = (d:ℝ) * (√(n:ℝ) * central (m + 1)) := by ring
    _ < (d:ℝ) * (1/√(2 * π)) := mul_lt_mul_of_pos_left c (by exact_mod_cast (by omega : 0 < d))
    _ = _ := by ring

theorem zero_ceiling {n : ℕ} (pos : 0 < n) : deficit n 0 ≤ 0 := by
  let r := (n - 1)/2
  let m := 2 * r + 0 + 1
  have lo : m ≤ n := by dsimp [r, m];omega
  have hi : n ≤ m + 1 := by dsimp [r, m];omega
  rw [deficit_model rfl lo hi]
  simpa using (loss_bounds (m:=m) (r:=r) (d:=0) rfl).2

/-- All affine dimensions delivered by families at the specified density with a downward closed double. -/
def dimensions (n : ℕ) (α : ℝ) : Set ℕ :=
  { k | ∃ A : Finset (𝔽₂ n), Green50Downsets.Downward (A + A) ∧ α ≤ (A.dens:ℝ) ∧
    maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) = k }

private theorem least_of_ceiling {c : ℝ} {n d : ℕ} (fits : d < n)
    (low : ∀ A : Finset (𝔽₂ n), Green50Downsets.Downward (A + A) → 1/2 - c/√(n:ℝ) ≤ (A.dens:ℝ) →
      n ≤ maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) + (d + 1))
    (hi : √(n:ℝ) * deficit n d ≤ c) :
    IsLeast (dimensions n (1/2 - c/√(n:ℝ))) (n - d - 1) := by
  have root : 0 < √(n:ℝ) := sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have le : deficit n d ≤ c/√(n:ℝ) := (le_div_iff₀ root).mpr (by rwa [mul_comm])
  unfold deficit at le
  obtain ⟨A, mass, down, ub⟩ := (density_iff n (n - d - 1) _).mpr
    (show 1/2 - c/√(n:ℝ) ≤ (capacity n (n - d - 1):ℝ)/2^n by linarith only [le])
  constructor
  · refine ⟨A, down, mass, ?_⟩
    have := low A down mass
    omega
  · rintro k ⟨B, hB, hM, rfl⟩
    have := low B hB hM
    omega

theorem least_critical {c : ℝ} (pos : 0 < c) (away : c ≠ 1/√(2 * π)) :
    ∀ᶠ n : ℕ in atTop, IsLeast (dimensions n (1/2 - c/√(n:ℝ))) (n-⌊c * √(2 * π)⌋₊-1) := by
  let d := ⌊c * √(2 * π)⌋₊
  have sp : 0 < √(2 * π) := by positivity
  have lo : (d:ℝ)/√(2 * π) ≤ c := (div_le_iff₀ sp).mpr (Nat.floor_le (by positivity))
  have big : c < (↑(d + 1):ℝ)/√(2 * π) := (lt_div_iff₀ sp).mpr
    ((Nat.floor_lt (by positivity)).mp (show ⌊c * √(2 * π)⌋₊ < d + 1 from Nat.lt_succ_self _))
  have floor := flat_floor (Nat.succ_pos d) big
  have ceiling : ∀ᶠ n : ℕ in atTop, √(n:ℝ) * deficit n d ≤ c := by
    by_cases many : 2 ≤ d
    · filter_upwards [eventually_gt_atTop d] with n hn using (finite_ceiling many hn).le.trans lo
    by_cases zero : d = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [zero]
      exact (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) (zero_ceiling hn)).trans pos.le
    have one : d = 1 := by omega
    have strict : (d:ℝ)/√(2 * π) < c := lt_of_le_of_ne lo (by simpa [one] using away.symm)
    have obs := (fixed_capacity_limit d (Nat.pos_of_ne_zero zero)).eventually (Iio_mem_nhds strict)
    exact obs.mono fun n h => h.le
  filter_upwards [eventually_gt_atTop d, floor, ceiling] with n hn low hi using least_of_ceiling hn low hi

/-- At the first nonzero endpoint the even and odd ambient ranks differ by one. -/
theorem least_first_endpoint (n : ℕ) (hn : 2 ≤ n) :
    IsLeast (dimensions n (1/2 - (1/√(2 * π))/√(n:ℝ))) (n - 2 + n%2) := by
  let c : ℝ := 1/√(2 * π)
  have cp : 0 < c := by dsimp [c];positivity
  let α : ℝ := 1/2 - c/√(n:ℝ)
  have every (A : Finset (𝔽₂ n)) (mass : α ≤ (A.dens:ℝ)) :
      n - 2 + n%2 ≤ maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) := by
    rw [←Green51CriticalWindow.critical_value n hn]
    exact guarantee_of_witness A mass
  by_cases odd : n%2 = 1
  · have floor (A : Finset (𝔽₂ n)) (_ : Green50Downsets.Downward (A + A)) (mass : α ≤ (A.dens:ℝ)) :
        n ≤ maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) + (0 + 1) := by
      have h := every A mass
      omega
    have hi := (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg (n:ℝ)) (zero_ceiling (by omega : 0 < n))).trans cp.le
    convert least_of_ceiling (c:=c) (d:=0) (by omega) floor hi using 1
    omega
  · let r := (n - 2)/2
    have shape : n = 2 * r + 1 + 1 := by dsimp [r];omega
    have model := deficit_model (n:=n) (m:=n) (d:=1) (r:=r) shape le_rfl (by omega)
    have bound := ball_mass_unshifted shape
    have lossle : loss n r ≤ central n := by
      unfold loss;norm_num at bound;linarith only [bound]
    have hi : √(n:ℝ) * deficit n 1 ≤ c := by
      rw [model]
      exact (mul_le_mul_of_nonneg_left lossle (sqrt_nonneg _)).trans (central_sqrt n).le
    have floor (A : Finset (𝔽₂ n)) (_ : Green50Downsets.Downward (A + A)) (mass : α ≤ (A.dens:ℝ)) :
        n ≤ maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) + (1 + 1) := by
      have h := every A mass
      omega
    convert least_of_ceiling (c:=c) (d:=1) (by omega) floor hi using 1
    omega

end Green51MiddleMass

#print axioms Green51MiddleMass.finite_ceiling
#print axioms Green51MiddleMass.zero_ceiling
#print axioms Green51MiddleMass.dimensions
#print axioms Green51MiddleMass.least_critical
#print axioms Green51MiddleMass.least_first_endpoint
