import Green51ExactSizeSumsetBounds

/-! # Explicit finite upper bounds at square-root cardinality -/

open scoped Pointwise

open Finset Green53BasisHoles Green51ExponentialDensityRate
namespace Green51BirthdayFlatBound
open scoped Classical

theorem half_dimension {n : ℕ} (hn : 0<n) :
    Green51.guaranteedMaxCosetDim n ((2:ℝ)^((n+1)/2)/2^n) ≤ overhead n+1 := by
  have h := finite_dimension (e:=(n+1)/2) hn (by omega)
  omega

theorem half_cardinality {n : ℕ} (hn : 0<n) :
    ∃ A : Finset (Cube n), A.card=2^((n+1)/2) ∧
      maxCosetDim (ZMod 2) (Cube n) (↑(A+A):Set _)≤overhead n+1 := by
  let e := (n+1)/2
  have he : e≤n := by dsimp [e];omega
  obtain ⟨A,card,cap⟩ := exact_size hn (Nat.pow_le_pow_right (by decide : 0<2) he)
  rw [Nat.clog_pow 2 e (by decide)] at cap
  exact ⟨A,card,cap.trans (by dsimp [e];omega)⟩

theorem square_root_comparison (n : ℕ) :
    (1:ℝ)/Real.sqrt (2^n) ≤ (2:ℝ)^((n+1)/2)/2^n := by
  let e := (n+1)/2
  have hp : (0:ℝ)<2^n := by positivity
  have hs := Real.sq_sqrt hp.le
  have hspos := Real.sqrt_pos.2 hp
  have even : n≤e+e := by dsimp [e];omega
  have upper : (2:ℝ)^n≤2^(e+e) := by gcongr <;> norm_num
  rw [pow_add] at upper
  have comp : Real.sqrt ((2:ℝ)^n)≤2^e := by nlinarith [pow_pos (by norm_num : (0:ℝ)<2) e]
  calc
    (1:ℝ)/Real.sqrt (2^n) = Real.sqrt (2^n)/2^n := by
      apply (div_eq_div_iff hspos.ne' hp.ne').2
      nlinarith
    _ ≤ _ := div_le_div_of_nonneg_right comp hp.le

theorem critical_dimension {n : ℕ} (hn : 0<n) :
    Green51.guaranteedMaxCosetDim n (1/Real.sqrt ((2:ℝ)^n)) ≤ overhead n+1 := by
  have den : (2:ℝ)^((n+1)/2)/2^n ≤ 1 := by
    apply (div_le_one (by positivity)).2
    have h : (n+1)/2≤n := by omega
    gcongr <;> norm_num
  exact (monotone_density (square_root_comparison n) den).trans (half_dimension hn)

end Green51BirthdayFlatBound

#print axioms Green51BirthdayFlatBound.half_dimension
#print axioms Green51BirthdayFlatBound.half_cardinality
#print axioms Green51BirthdayFlatBound.square_root_comparison
#print axioms Green51BirthdayFlatBound.critical_dimension
