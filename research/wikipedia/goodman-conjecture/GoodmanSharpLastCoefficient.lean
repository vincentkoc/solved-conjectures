import GoodmanExtremalValence

/-! Attainment of the final rational interpolation weight in the original valency class. -/
open Filter Finset
open scoped Topology
namespace GoodmanConjecture.RationalCoefficients

private theorem analytic_extremal (p : ℕ) : AnalyticAt ℂ (extremal p) 0 := by
  unfold extremal mobius
  have ne : (1 : ℂ)-0 ≠ 0 := by norm_num
  fun_prop

private theorem advance (p n : ℕ) :
    coeff (extremal (p+1)) (n+1)-coeff (extremal (p+1)) n = coeff (extremal p) n := by
  have germ : (fun z : ℂ => (1-1*z)*extremal (p+1) z) =ᶠ[𝓝 0] fun z => z*extremal p z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz
    have ne : 1-z ≠ 0 := by
      intro h
      have e : z=1 := by linear_combination -h
      simp [e] at hz
    simp only [one_mul,extremal,pow_succ,mobius]
    field_simp
  have hc : coeff (fun z : ℂ => (1-1*z)*extremal (p+1) z) (n+1)=
      coeff (fun z => z*extremal p z) (n+1) := by
    unfold coeff
    rw [Filter.EventuallyEq.iteratedDeriv_eq _ germ]
  rw [mul_factor (analytic_extremal _) 1 n,mul_variable (analytic_extremal _) n,one_mul] at hc
  exact hc

private theorem constant_coeff (n : ℕ) : coeff (extremal 0) (n+1)=0 := by
  have he : extremal 0=(fun _ : ℂ => 1) := funext (fun z => pow_zero (mobius z))
  simp [he,coeff,iteratedDeriv_const]

theorem extremal_coeff (p n : ℕ) : coeff (extremal (p+1)) (n+1)=n.choose p := by
  induction n generalizing p with
  | zero =>
    have eq := advance p 0
    have zero : coeff (extremal (p+1)) 0 = 0 := by simp [coeff,extremal,mobius]
    rw [zero,sub_zero] at eq
    cases p <;> simpa [coeff,extremal,mobius] using eq
  | succ n ih =>
    have eq := advance p (n+1)
    rw [ih p] at eq
    cases p with
    | zero =>
      rw [constant_coeff] at eq
      simpa using sub_eq_zero.mp eq
    | succ p =>
      rw [ih p] at eq
      rw [Nat.choose_succ_succ,Nat.cast_add]
      linear_combination eq

theorem last_weight {p n : ℕ} (h : p < n) :
    weight (p+1) n p=n.choose p := by
  have eq := Nat.choose_mul_factorial_mul_factorial h.le
  have split : n-p=(n-(p+1))+1 := by omega
  rw [split,Nat.factorial_succ] at eq
  have diff : 0 < (n : ℝ)-p := sub_pos.mpr (by exact_mod_cast h)
  have cast : ((n-(p+1) : ℕ) : ℝ)+1=(n : ℝ)-p := by
    rw [← Nat.cast_sub h.le,split]
    push_cast
    rfl
  unfold weight
  simp only [Nat.add_sub_cancel,Nat.sub_self,Nat.factorial_zero,Nat.cast_one,mul_one]
  apply (div_eq_iff (by positivity)).mpr
  have hc : (n.choose p : ℝ)*p.factorial*((((n-(p+1) : ℕ) : ℝ)+1)*(n-(p+1)).factorial)=n.factorial := by exact_mod_cast eq
  rw [cast] at hc
  linear_combination -hc

theorem sharp_last_weight {p n : ℕ} (h : p < n) :
    ∃ f : ℂ → ℂ, IsPValent f (p+1) ∧ IsNormalized f ∧ DiskQuotient f (p+1) ∧
      (∀ j < p, coeff f (j+1)=0) ∧ coeff f (p+1)=1 ∧
      ‖coeff f (n+1)‖=weight (p+1) n p := by
  refine ⟨extremal (p+1),extremal_valent (by omega),extremal_normalized (by omega),
    extremal_quotient _,?_,?_,?_⟩
  · intro j hj
    rw [extremal_coeff,Nat.choose_eq_zero_of_lt hj,Nat.cast_zero]
  · simp [extremal_coeff]
  · rw [extremal_coeff,last_weight h]
    simp

#print axioms GoodmanConjecture.RationalCoefficients.extremal_coeff
#print axioms GoodmanConjecture.RationalCoefficients.last_weight
#print axioms GoodmanConjecture.RationalCoefficients.sharp_last_weight
end GoodmanConjecture.RationalCoefficients
