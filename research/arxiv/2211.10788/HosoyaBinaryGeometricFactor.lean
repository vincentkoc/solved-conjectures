import HosoyaBinaryNormalForms
import HosoyaBinaryPolynomialFactors
import HosoyaBinaryFactorObstruction

/-! A product equal to a Hosoya progression must have a geometric factor when
one factor has a single characteristic root. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open HosoyaRadicalClasses Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [Algebra Golden K]

def Geometric (f : ℕ → K) : Prop := ∃ a : K, ∀ n, f n=f 0*a^n

theorem geometric_of_one_frequency {f g : ℕ → K} {r d : ℕ} {t s : K} (hd : 0<d)
    (one : OneFrequency f)
    (other : OneFrequency g ∨ TwoFrequencies t s g)
    (prod : ∀ n : ℕ, f n*g n=(lucasFibonacciSum (r+d*n):K)) : Geometric f := by
  let h := algebraMap Golden K
  obtain ⟨a,ha,p,hf⟩ := one
  have expand : ∃ b c : K, ∃ Q R : K[X],
      ∀ n : ℕ, g n = b^n*Q.eval (n:K)+c^n*R.eval (n:K) := by
    rcases other with ⟨b,_,q,hg⟩ | ⟨b,c,B,C',_,_,_,_,_,_,_,hg⟩
    · exact ⟨b,1,q,0,fun n => by simpa [mul_comm] using hg n⟩
    · exact ⟨b,c,C B,C C',fun n => by simpa [mul_comm] using hg n⟩
  obtain ⟨b,c,Q,R,hg⟩ := expand
  obtain ⟨hu,huv,hU⟩ := distinct_progression r d hd
  have matchTerms (n : ℕ) :
      p.eval (n:K)*((a*b)^n*Q.eval (n:K)+(a*c)^n*R.eval (n:K)) =
      (h (phi^d))^n*h (plusAmp r)+(h (conjugate^d))^n*h (minusAmp r) := by
    have bin := congrArg h (binet_progression r d n)
    simp only [map_add,map_mul,map_pow,map_natCast] at bin
    rw [←prod n,hf,hg] at bin
    simp only [mul_pow,map_pow]
    linear_combination bin
  have deg := common_polynomial_constant (h.injective.ne huv) (fun z => hu (h.injective (z.trans (map_zero h).symm)))
    (fun z => hU (h.injective (z.trans (map_zero h).symm))) matchTerms
  have cp := eq_C_of_natDegree_eq_zero deg
  exact ⟨a,fun n => by rw [hf n,hf 0,cp]; simp⟩

#print axioms geometric_of_one_frequency
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
