import HosoyaPolynomialFactorBudgets
import HosoyaFiveQuinticTests

/-! Dilation of the rootless intersective quintic imposes an exact
parameter cost. A root at level 5^(5s) already forces 5^s into the parameter. -/
namespace Arxiv.«2211.10788».FactorBudget
open Polynomial PrimeFibre ArithmeticFunction
open scoped ArithmeticFunction.Omega

def form (a x : ℤ) : ℤ := (x^3+19*a^3)*(x^2+a*x+a^2)

theorem form_dilate (a b x : ℤ) : form (a*b) (a*x)=a^5*form b x := by unfold form;ring

private theorem five_dvd_arg {a x : ℤ} (h : 5 ∣ form (5*a) x) : 5∣x := by
  have eq : form (5*a) x = x^5 + 5*(a*(x^4+5*a*x^3+19*(5*a)^2*x^2+19*(5*a)^3*x+19*(5*a)^4)) := by
    unfold form;ring
  rw [eq] at h
  have power := (dvd_add_left (dvd_mul_right (5:ℤ) _)).mp h
  exact (by norm_num : Prime (5:ℤ)).dvd_of_dvd_pow power

theorem force_five_power (s : ℕ) (x : ℤ) (hit : (5:ℤ)^(5*s) ∣ form (5^s) x) : (5:ℤ)^s ∣ x := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    rw [show (5:ℤ)^(s+1)=5*5^s by ring] at hit ⊢
    have div := five_dvd_arg ((dvd_pow_self (5:ℤ) (by omega : 5*(s+1)≠0)).trans hit)
    obtain ⟨u,rfl⟩ := div
    rw [form_dilate,show 5*(s+1)=5+5*s by omega,pow_add] at hit
    have h := (mul_dvd_mul_iff_left (by norm_num : (5:ℤ)^5≠0)).mp hit
    exact mul_dvd_mul_left _ (ih u h)

theorem excludes_negative_five {s : ℕ} (sp : 0<s) (x : ℤ) :
    ¬form (5^s) x ≡ -5 [ZMOD (25:ℤ)] := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero sp.ne'
  rw [pow_succ']
  intro h
  have hz : form (5*5^t) x ≡ 0 [ZMOD (5:ℤ)] :=
    (h.of_dvd (by decide : (5:ℤ)∣25)).trans (by decide)
  obtain ⟨u,rfl⟩ := five_dvd_arg (Int.modEq_zero_iff_dvd.mp hz)
  rw [form_dilate] at h
  have z : (5:ℤ)^5*form (5^t) u ≡ 0 [ZMOD 25] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (by decide : (25:ℤ)∣5^5) _)
  exact (by decide : ¬(-5:ℤ) ≡ 0 [ZMOD 25]) (h.symm.trans z)

noncomputable def quintic (s : ℕ) : ℤ[X] :=
  (X^3+C (19*((5:ℤ)^s)^3))*(X^2+C (5^s)*X+C (((5:ℤ)^s)^2))

theorem quintic_eval (s : ℕ) (x : ℤ) : (quintic s).eval x = form (5^s) x := by
  simp [quintic,form]

theorem quintic_budget (s k : ℕ) : cofinalRoots (quintic s) k ↔ s<k := by
  constructor
  · intro roots
    obtain ⟨n,big,budget,div⟩ := roots (5^(5*s)) (by positivity) (5^s)
    rw [quintic_eval] at div
    have forced := force_five_power s n (by exact_mod_cast div)
    have cut := proper_divisor_budget budget.1 (by exact_mod_cast forced : 5^s∣n) big
    simpa only [cardFactors_apply_prime_pow (by decide : Nat.Prime 5),budget.2] using cut
  · intro cost
    apply roots_of_scaling (d:=5^s) (by positivity)
    · simpa only [cardFactors_apply_prime_pow (by decide : Nat.Prime 5)] using cost
    have adm : QuinticIndex.Admissible 19 := by
      refine ⟨Or.inl (by decide),?_⟩
      intro p pp div
      have same := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 19)).mp (by exact_mod_cast div)
      subst p
      decide
    intro m mp
    obtain ⟨p,big,pr,hit⟩ := (QuinticIndex.prime_roots_iff 19).mpr adm m mp m
    have cp := pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt mp big)
    refine ⟨p,cp.isCoprime,?_⟩
    rw [eval_scale,quintic_eval,Nat.cast_pow,Nat.cast_ofNat]
    have scaled := form_dilate ((5:ℤ)^s) 1 p
    rw [mul_one] at scaled
    rw [scaled]
    exact dvd_mul_of_dvd_right (by simpa [form,QuinticIndex.fibre] using hit : (m:ℤ)∣form 1 p) _

#print axioms force_five_power
#print axioms excludes_negative_five
#print axioms quintic_budget
end Arxiv.«2211.10788».FactorBudget
