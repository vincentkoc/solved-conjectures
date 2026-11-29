import Green51DownwardCriticalWindow

/-! # The least eventual codimension for downward closed doubles -/

open Finset Filter Real Green53ParityThreshold Green51HammingCapacity Green51DownwardDiameter
open scoped Classical Pointwise Topology
namespace Green51MiddleMass

def CriticalLaw (c : ℝ) (b : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : Finset (𝔽₂ n), Green50Downsets.Downward (A + A) →
    1/2 - c/√(n:ℝ) < (A.dens:ℝ) →
    n ≤ maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) + b

/-- A parity-aligned Hamming ball attains the strict density threshold at every integer endpoint. -/
theorem ball_above {c : ℝ} (pos : 0 < c) {d : ℕ} (range : (d:ℝ) ≤ c * √(2 * π)) (r : ℕ) :
    let n := 2 * r + d + 1
    1/2 - c/√(n:ℝ) < ((Green50Sharp.ball n r).dens:ℝ) := by
  let n := 2 * r + d + 1
  have root : 0 < √(n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by dsimp [n];omega))
  have hi : (d:ℝ) * central n < c/√(n:ℝ) := by
    by_cases dz : d = 0
    · rw [dz, Nat.cast_zero, zero_mul]; positivity
    apply (lt_div_iff₀ root).mpr
    calc
      _ = (d:ℝ) * (√(n:ℝ) * central n) := by ring
      _ < d * (1/√(2 * π)) := mul_lt_mul_of_pos_left (central_sqrt n) (by exact_mod_cast Nat.pos_of_ne_zero dz)
      _ = (d:ℝ)/√(2 * π) := by ring
      _ ≤ c := (div_le_iff₀ (by positivity)).mpr range
  have bound := ball_mass_unshifted (n:=n) (r:=r) (d:=d) rfl
  change 1/2 - c/√(n:ℝ) < ((Green50Sharp.ball n r).dens:ℝ)
  linarith only [hi, bound]


theorem flat_floor {c : ℝ} {b : ℕ} (pos : 0 < b) (cmp : c < (b:ℝ)/√(2 * π)) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset (𝔽₂ n), Green50Downsets.Downward (A + A) →
      1/2 - c/√(n:ℝ) ≤ (A.dens:ℝ) →
      n ≤ maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) + b := by
  have lim := fixed_capacity_limit b pos
  have eventually := lim.eventually (Ioi_mem_nhds cmp)
  filter_upwards [eventually, eventually_gt_atTop b] with n obs rank
  intro A down mass
  by_contra! fail
  have dim : maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) ≤ n - b - 1 := by omega
  have cap := (density_iff n (n - b - 1) (A.dens:ℝ)).mp ⟨A, le_rfl, down, dim⟩
  have sn : 0 < √(n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  change c < √(n:ℝ) * deficit n b at obs
  have small : c/√(n:ℝ) < deficit n b :=
    (div_lt_iff₀ sn).mpr (by simpa [mul_comm] using obs)
  unfold deficit at small
  linarith only [small, mass, cap]

theorem critical_iff {c : ℝ} (pos : 0 < c) (b : ℕ) :
    CriticalLaw c b ↔ ⌊c * √(2 * π)⌋₊+1 ≤ b := by
  have spi : 0 < √(2 * π) := by positivity
  constructor
  · intro law
    obtain ⟨N, hn⟩ := eventually_atTop.mp law
    let d := ⌊c * √(2 * π)⌋₊
    let n := 2 * N + d + 1
    let A := Green50Sharp.ball n N
    have down : Green50Downsets.Downward (A + A) := by
      rw [show A + A = Green50Sharp.ball n (2 * N) from Green51TopLayers.ball_double n N]
      exact downward_ball _ _
    have hi := ball_above pos (d:=d) (Nat.floor_le (by positivity)) N
    have h := hn n (by dsimp [n];omega) A down hi
    dsimp only [A] at h
    rw [Green51TopLayers.doubled_dimension] at h
    change d + 1 ≤ b
    dsimp only [n] at h
    omega
  · intro bound
    have big : c * √(2 * π) < (b:ℝ) := (Nat.floor_lt (by positivity)).mp (by omega)
    have cmp : c < (b:ℝ)/√(2 * π) := (lt_div_iff₀ spi).mpr big
    filter_upwards [flat_floor (by omega : 0 < b) cmp] with n h
    exact fun A down mass => h A down mass.le

end Green51MiddleMass

#print axioms Green51MiddleMass.CriticalLaw
#print axioms Green51MiddleMass.ball_above
#print axioms Green51MiddleMass.flat_floor
#print axioms Green51MiddleMass.critical_iff
