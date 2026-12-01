import Green51BinaryMissedRowIdentity

/-! # critical probabilities and their recurrence across adjacent offsets -/

open scoped Pointwise

open Filter
open scoped Topology

namespace Green51CubicMatrixProfile

noncomputable def criticalMass (d n : ℕ) : ℝ := Classical.choose (diagonal_limit d n)

theorem tends_mass (d n : ℕ) :
    Tendsto (fun j => missed (d+j) (n+j)) atTop (𝓝 (criticalMass d n)) :=
  (Classical.choose_spec (diagonal_limit d n)).1

theorem mass_error (d n j : ℕ) :
    |missed (d+j) (n+j)-criticalMass d n| ≤ 2*(1/2:ℝ)^(n+j) :=
  (Classical.choose_spec (diagonal_limit d n)).2 j

theorem mass_unit (d n : ℕ) : 0 ≤ criticalMass d n ∧ criticalMass d n ≤ 1 :=
  ⟨ge_of_tendsto' (tends_mass d n) (fun j => (missed_unit _ _).1),
    le_of_tendsto' (tends_mass d n) (fun j => (missed_unit _ _).2)⟩

theorem mass_row (d n : ℕ) : criticalMass d n=
    ((2:ℝ)^n/2^(d+1))*(1-criticalMass (d+1) n) := by
  let a := (2:ℝ)^n/2^(d+1)
  have id (j : ℕ) : missed (d+(j+1)) (n+(j+1)) =
      a*(1-missed (d+1+j) (n+j))+(1/2:ℝ)^(d+1+j)*missed (d+1+j) (n+j) := by
    have h := row_identity (d+1+j) (n+j)
    rw [show d+(j+1)=d+1+j by omega,show n+(j+1)=n+j+1 by omega,one_div_pow]
    have p : (2:ℝ)^(d+1+j) ≠ 0 := by positivity
    have norm : (2:ℝ)^(d+1+j)*a=2^(n+j) := by
      dsimp [a]
      simp only [pow_add]
      field_simp
    apply (mul_right_inj' p).mp
    calc
      (2:ℝ)^(d+1+j)*missed (d+1+j) (n+j+1) =
          2^(n+j)-(2^(n+j)-1)*missed (d+1+j) (n+j) := by linarith only [h]
      _ = _ := by rw [←norm];field_simp [p];ring
  have hl : Tendsto (fun j => missed (d+(j+1)) (n+(j+1))) atTop (𝓝 (criticalMass d n)) :=
    (tends_mass d n).comp (tendsto_add_atTop_nat 1)
  have hz : Tendsto (fun j : ℕ => (1/2:ℝ)^(d+1+j)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)
    simpa only [pow_add,mul_zero] using h.const_mul ((1/2:ℝ)^(d+1))
  have hr := (((tendsto_const_nhds (x := (1:ℝ))).sub (tends_mass (d+1) n)).const_mul a).add (hz.mul (tends_mass (d+1) n))
  simp only [zero_mul,add_zero] at hr
  exact tendsto_nhds_unique (hl.congr (fun j => id j)) hr

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.criticalMass
#print axioms Green51CubicMatrixProfile.tends_mass
#print axioms Green51CubicMatrixProfile.mass_error
#print axioms Green51CubicMatrixProfile.mass_unit
#print axioms Green51CubicMatrixProfile.mass_row
