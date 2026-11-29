import Green35WindowPartition
import Green35WindowRealization

/-! The unit-interval window relaxation and its two-sided finite comparison with Green 35. -/
namespace Green35Window
open MeasureTheory Finset
open scoped Convolution ENNReal

/-- The set of feasible upper bounds on the window scores of at least one probability vector. -/
def feasible (n : ℕ) : Set ℝ := {M | 0 ≤ M ∧ ∃ p : Fin n → ℝ, IsProfile p ∧ WindowCap p M}

/-- The infimum of the Cloninger–Steinerberger finite window objective in unit normalization. -/
noncomputable def value (n : ℕ) := sInf (feasible n)

theorem feasible_nonempty {n : ℕ} (hn : 0 < n) : (feasible n).Nonempty := by
  let p (i : Fin n) : ℝ := if i.val = 0 then 1 else 0
  have hsum : ∑ i, p i = 1 := by
    have eq (i : Fin n) : p i = if i = (⟨0,hn⟩ : Fin n) then 1 else 0 := by simp [p,Fin.ext_iff]
    simp [eq]
  have hp : IsProfile p := ⟨fun i => by dsimp [p];split <;> norm_num, hsum⟩
  refine ⟨n, Nat.cast_nonneg _, p, hp, ?_⟩
  intro l h
  have mass : windowMass p l h ≤ (∑ i, p i) * ∑ j, p j := by
    unfold windowMass
    rw [sum_mul_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    split <;> first | exact le_rfl | exact mul_nonneg (hp.1 i) (hp.1 j)
  rw [hsum,one_mul] at mass
  apply (mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg n)).trans
  nlinarith [mul_nonneg (Nat.cast_nonneg h : (0:ℝ) ≤ h) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem value_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ value n :=
  le_csInf (feasible_nonempty hn) (fun _ h => h.1)

theorem value_le {n : ℕ} {M : ℝ} (hM : M ∈ feasible n) : value n ≤ M :=
  csInf_le (show BddBelow (feasible n) from ⟨0,fun _ h => h.1⟩) hM

theorem loss_pos {n h : ℕ} (hn : 0 < n) (hh : 0 < h) : 0 < loss n h := by
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  unfold loss
  exact div_pos (mul_pos (by linarith) (by positivity)) (by positivity)

/-- The lower bound from the continuous bin-mass argument for every unit-interval density. -/
theorem value_le_green {n : ℕ} (hn : 0 < n) : ENNReal.ofReal (value n) ≤ Green35.c ⊤ := by
  apply le_sInf
  rintro _ ⟨f,hf,rfl⟩
  let M := eLpNorm (f ⋆ f) ⊤
  by_cases top : M = ⊤
  · change ENNReal.ofReal (value n) ≤ M
    rw [top];exact le_top
  have bound : ∀ᵐ x, (f ⋆ f) x ≤ M.toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := f ⋆ f) (μ := volume)] with x hx
    have h := (Real.ofReal_le_enorm ((f ⋆ f) x)).trans hx
    rw [← eLpNorm_exponent_top] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ M.toReal)).mp
      (by simpa only [ENNReal.ofReal_toReal top] using h)
  obtain ⟨p,hp,hsum,hcap⟩ := partition_profile hn hf.1 hf.2.1 0 (d:=1) zero_lt_one bound
  have mass : ∫ t in (0:ℝ)..(0+1:ℝ), f t = 1 := by
    rw [zero_add, intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact hf.2.2.2
    · intro t ht; by_contra hft;exact ht (hf.2.2.1 hft)
  rw [mass] at hsum
  rw [one_mul] at hcap
  have hval := value_le (show M.toReal ∈ feasible n from ⟨ENNReal.toReal_nonneg,p,⟨hp,hsum⟩,hcap⟩)
  exact (ENNReal.ofReal_le_ofReal hval).trans_eq (ENNReal.ofReal_toReal top)

/-- The reverse inequality holds at the very same finite resolution. -/
theorem green_le_value {n h : ℕ} (hn : 0 < n) (hh : 0 < h) :
    (Green35.c ⊤).toReal ≤ loss n h * value n := by
  have lp := loss_pos hn hh
  rw [mul_comm,← div_le_iff₀ lp]
  apply le_csInf (feasible_nonempty hn)
  rintro M ⟨hM,p,hp,hcap⟩
  have g := green_le_window hn hh hp hcap
  have bound := ENNReal.toReal_mono ENNReal.ofReal_ne_top g
  rw [ENNReal.toReal_ofReal (mul_nonneg lp.le hM)] at bound
  exact (div_le_iff₀ lp).mpr (by simpa only [mul_comm M] using bound)

/-- At every resolution the value from unit-interval windows also tests Tao's half-length constant. -/
theorem half_le_value {n h : ℕ} (hn : 0 < n) (hh : 0 < h) :
    Constant1a.C1a ≤ 2 * loss n h * value n := by
  have lp : 0 < 2*loss n h := mul_pos (by norm_num) (loss_pos hn hh)
  rw [mul_comm (2*loss n h),← div_le_iff₀ lp]
  apply le_csInf (feasible_nonempty hn)
  rintro M ⟨hM,p,hp,hcap⟩
  exact (div_le_iff₀ lp).mpr (by simpa only [mul_comm M] using half_le_window hn hh hp hM hcap)

#print axioms feasible
#print axioms value
#print axioms feasible_nonempty
#print axioms value_nonneg
#print axioms value_le
#print axioms loss_pos
#print axioms value_le_green
#print axioms green_le_value
#print axioms half_le_value
end Green35Window
