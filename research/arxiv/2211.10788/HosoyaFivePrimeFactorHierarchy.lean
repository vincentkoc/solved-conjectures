import HosoyaFactorBudgetTests
import HosoyaQuinticBudgetDepth

/-! The same prime output separates every successive parameter budget
on monic quintic subsequences and never occurs at an integer parameter. -/
namespace Arxiv.«2211.10788».FactorBudget
open Polynomial Finset ArithmeticFunction PrimeFibre CongruenceClosure ProgressionClosure AlmostPrimeClosure
open scoped ArithmeticFunction.Omega Classical
noncomputable section

private theorem fibres_five {z : ℤ} (eq : signed z=5) : z=2 ∨ z= -3 := by
  have bd := signed_index_bound z
  rw [eq] at bd
  have hi : z≤7 := by omega
  have lo : -7≤z := by omega
  interval_cases z <;> revert eq <;> decide +kernel

theorem signed_quintic_budget (s k : ℕ) {E : ℕ} (he : 0<E) :
    budgetTests (quintic s) 2 1 E k 5 ↔ s<k := by
  rw [budget_tests_iff_fibre _ _ _ (by decide : 0<1) he]
  constructor
  · rintro ⟨w,mem,all⟩
    have val : signed (2+w)=5 := by simpa using (mem_filter.mp mem).2
    rcases fibres_five val with h|h
    · have zero : w=0 := by omega
      simpa only [zero,C_0,sub_zero,quintic_budget] using all
    · have eq : w= -5 := by omega
      obtain ⟨n,big,budget,hit⟩ := all 25 (by decide) 1
      by_cases sp : 0<s
      · have cl := (subtract_target (quintic s) n w 25).mp hit
        rw [quintic_eval,eq] at cl
        exact (excludes_negative_five sp n cl).elim
      · have positive := cardFactors_pos_iff_one_lt.mpr big
        rw [budget.2] at positive
        omega
  · intro cost
    refine ⟨0,?_,?_⟩
    · apply mem_filter.mpr
      exact ⟨mem_Icc.mpr (by norm_num),by decide +kernel⟩
    · simpa only [C_0,sub_zero,quintic_budget] using cost

def naturalQuintic (s n : ℕ) := (n^3+19*(5^s)^3)*(n^2+5^s*n+(5^s)^2)

theorem quintic_shape (s : ℕ) : (quintic s).Monic ∧ (quintic s).natDegree=5 := by
  unfold quintic
  constructor
  · monicity!
  · compute_degree!

theorem natural_value_at (s n : ℕ) :
    signed (2+(quintic s).eval (n:ℤ))=(lucasFibonacciSum (2+naturalQuintic s n):ℤ) := by
  rw [quintic_eval]
  convert signed_nat (2+naturalQuintic s n) using 2
  simp [naturalQuintic,form]

theorem natural_quintic_budget (s k : ℕ) {E : ℕ} (he : 0<E) :
    (∀ M : ℕ, 0<M → M.Coprime E → ∀ B : ℕ, ∃ n : ℕ, B<n ∧ Nat.IsAlmostPrime k n ∧
      lucasFibonacciSum (2+naturalQuintic s n) ≡ 5 [MOD M]) ↔ s<k := by
  rw [←signed_quintic_budget s k he]
  simp only [budgetTests,Nat.cast_ofNat,Nat.cast_one,one_mul,natural_value_at,←Int.natCast_modEq_iff]

theorem quintic_misses_five (s : ℕ) (x : ℤ) : signed (2+(quintic s).eval x)≠5 := by
  rw [quintic_eval]
  intro hit
  cases s with
  | zero => exact QuinticIndex.five_quintic_false_positive.2 x (by simpa [form,QuinticIndex.fibre] using hit)
  | succ s =>
    rcases fibres_five hit with a|a
    · have z : form (5^(s+1)) x=0 := by omega
      obtain ⟨u,rfl⟩ := force_five_power (s+1) x (z ▸ dvd_zero _)
      have scaled := form_dilate ((5:ℤ)^(s+1)) 1 u
      rw [mul_one] at scaled
      rw [scaled] at z
      have raw := (mul_eq_zero.mp z).resolve_left (by positivity)
      have zero : QuinticIndex.fibre 19 u=0 := by simpa [form,QuinticIndex.fibre] using raw
      exact QuinticIndex.five_quintic_false_positive.2 u (by rw [zero,add_zero];decide)
    · apply excludes_negative_five (Nat.succ_pos s) x
      exact (show form (5^(s+1)) x= -5 by omega) ▸ Int.ModEq.refl _

theorem all_quintic_tests (s k : ℕ) {E : ℕ} (he : 0<E) :
    (∀ M : ℕ, 0<M → M.Coprime E → ∃ n : ℕ, Nat.IsAlmostPrime k n ∧
      lucasFibonacciSum (2+naturalQuintic s n) ≡ 5 [MOD M]) ↔ s<k := by
  have mono : Monotone (naturalQuintic s) := by
    intro x y le
    unfold naturalQuintic
    gcongr
  have sep := restricted_modular_hits_iff (naturalQuintic s) mono (Nat.IsAlmostPrime k)
    (r:=2) (d:=1) he (5:ℤ)
  have no : ¬∃ n : ℕ, Nat.IsAlmostPrime k n ∧ (lucasFibonacciSum (2+naturalQuintic s n):ℤ)=5 := by
    rintro ⟨n,_,eq⟩
    exact quintic_misses_five s n ((natural_value_at ..).trans eq)
  have reduce (u M : ℕ) : (u:ℤ) ≡ (5:ℤ) [ZMOD M] ↔ u ≡ 5 [MOD M] :=
    Int.natCast_modEq_iff (b:=5)
  simp only [Hit,one_mul,no,false_or,reduce] at sep
  exact sep.trans (natural_quintic_budget s k he)

#print axioms quintic_shape
#print axioms all_quintic_tests
#print axioms signed_quintic_budget
#print axioms natural_quintic_budget
#print axioms quintic_misses_five
end
end Arxiv.«2211.10788».FactorBudget
