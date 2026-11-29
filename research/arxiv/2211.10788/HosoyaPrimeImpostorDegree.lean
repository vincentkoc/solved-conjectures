import HosoyaLowDegreeFibreTests
import HosoyaFiveQuinticTests

/-! Five is the least degree of a monic index polynomial that passes every
cofinal prime-parameter congruence test for the value five while missing
that value at every bilateral integer parameter. -/
namespace Arxiv.«2211.10788».RootObstruction
open Polynomial CongruenceClosure QuinticIndex
open scoped Classical
noncomputable section

def primeImpostorDegrees : Set ℕ :=
  {k | ∃ P : ℤ[X], P.Monic ∧ P.natDegree=k ∧
    (∀ M : ℕ, 0<M → ∀ B : ℕ, ∃ p : ℕ, B<p ∧ p.Prime ∧
      signed (2+P.eval (p:ℤ)) ≡ 5 [ZMOD M]) ∧
    ∀ x : ℤ, signed (2+P.eval x)≠5}

def quintic19 : ℤ[X] := (X^3+C 19)*(X^2+X+1)

theorem quintic19_monic_degree : quintic19.Monic ∧ quintic19.natDegree=5 := by
  unfold quintic19
  constructor
  · apply Monic.mul
    · exact monic_X_pow_add_C _ (by decide)
    · rw [add_assoc]
      apply monic_X_pow_add
      compute_degree
      norm_num
  · compute_degree <;> norm_num

theorem quintic19_eval (x : ℤ) : quintic19.eval x=fibre 19 x := by simp [quintic19,fibre]

theorem least_prime_impostor_degree : IsLeast primeImpostorDegrees 5 := by
  obtain ⟨tests,missing⟩ := five_quintic_false_positive
  constructor
  · refine ⟨quintic19,quintic19_monic_degree.1,quintic19_monic_degree.2,?_,?_⟩
    · intro M mp B
      obtain ⟨p,big,pr,hit⟩ := tests M mp B
      refine ⟨p,big,pr,?_⟩
      have idx : 2+quintic19.eval (p:ℤ)=((2+index 19 p:ℕ):ℤ) := by
        rw [quintic19_eval]
        simp [fibre,index]
      rw [idx,signed_nat]
      exact Int.natCast_modEq_iff.mpr hit
    · simpa only [quintic19_eval] using missing
  · rintro k ⟨P,hm,hk,tests,missing⟩
    by_contra! low
    have deg : P.natDegree≤4 := by omega
    have pass : ∀ M : ℕ, 0<M → M.Coprime 1 → ∃ x : ℤ, signed (2+(1:ℕ)*P.eval x) ≡ 5 [ZMOD M] := by
      intro M mp _
      obtain ⟨p,_,_,hit⟩ := tests M mp 0
      exact ⟨p,by simpa using hit⟩
    obtain ⟨x,hx⟩ := (polynomial_local_global (d:=1) (E:=1) hm deg (by decide) (by decide) 2 5).mp pass
    exact missing x (by simpa using hx)

#print axioms quintic19_monic_degree
#print axioms least_prime_impostor_degree
end
end Arxiv.«2211.10788».RootObstruction
