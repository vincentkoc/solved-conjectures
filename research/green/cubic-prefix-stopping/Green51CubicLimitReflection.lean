import Green51BinaryCriticalMassRecurrence

/-! # reflection of the limiting even-dimensional cover probabilities -/

open scoped Pointwise

open Filter Green51CubicMatrixProfile
open scoped Topology

namespace Green51CubicStoppingTimes

theorem shift_mass (d n : ℕ) : criticalMass (d+1) (n+1)=criticalMass d n := by
  have a := (tends_mass d n).comp (tendsto_add_atTop_nat 1)
  have b : Tendsto (fun j : ℕ => missed (d+1+j) (n+1+j)) atTop (𝓝 (criticalMass d n)) := by
    convert a using 1
    funext j
    change missed (d+1+j) (n+1+j)=missed (d+(j+1)) (n+(j+1))
    congr 1 <;> omega
  exact tendsto_nhds_unique (tends_mass (d+1) (n+1)) b

theorem reflection (b : ℕ) : criticalMass b 0+criticalMass 0 (b+1)=1 := by
  induction b with
  | zero =>
    have row := mass_row 0 1
    rw [shift_mass 0 0] at row
    norm_num at row
    linarith only [row]
  | succ b ih =>
    have low := mass_row b 0
    have high := mass_row 0 (b+1+1)
    rw [shift_mass 0 (b+1)] at high
    have hp : (2:ℝ)^(b+1)≠0 := by positivity
    rw [pow_zero] at low
    field_simp [hp] at low
    rw [pow_succ (2:ℝ) (b+1)] at high
    norm_num at high
    nlinarith only [low,high,congrArg (fun v : ℝ => (2:ℝ)^(b+1)*v) ih]

theorem symmetric_tails (k : ℕ) :
    1-criticalMass 0 (k+1)=criticalMass k 0 := by linarith only [reflection k]

end Green51CubicStoppingTimes

#print axioms Green51CubicStoppingTimes.shift_mass
#print axioms Green51CubicStoppingTimes.reflection
#print axioms Green51CubicStoppingTimes.symmetric_tails
