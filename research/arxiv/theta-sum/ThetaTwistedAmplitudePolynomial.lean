import ThetaCompositeAmplitudePolynomials
import ThetaPrimeAmplitudeModel

/-! A fixed character twist of a finite composite-amplitude cutoff is a prime-level character polynomial independent of the moving prime. -/
namespace Arxiv.«2501.03234».ThetaTwistedAmplitudePolynomial
open Finset Complex DirichletCharacter ThetaCoprimeCharacterTensor ThetaConductorPolynomials
open ThetaPrimeAmplitudeModel ThetaDirichletEuler ThetaCompositeAmplitudePolynomials ThetaRamifiedHarmonicGrid
open scoped ComplexConjugate
noncomputable section
variable {d : ℕ} (η : DirichletCharacter ℂ d)

def twist (n : ℕ) := c (η (n:ZMod d))*var n
def invTwist (n : ℕ) := c (η⁻¹ (n:ZMod d))*bar n
def localFactor (l : ℕ) : Poly := if l=2 then 0 else if l∣d then 1 else
  (1-invTwist η l)*(1-twist η l*c (l:ℂ)⁻¹)*c (((l:ℝ)/(l-1):ℝ):ℂ)
def model (M T : ℕ) : Poly := (2-twist η 2)^2*
  (∑ n∈range T,(∏ l∈n.primeFactors,localFactor η l)*c ((n:ℂ)^2)⁻¹)*
  (∑ n∈Ico 1 M,twist η n*c (n:ℂ)⁻¹)^2

variable [NeZero d] {p : ℕ} [Fact p.Prime]

theorem twist_eq (χ : DirichletCharacter ℂ p) (n : ℕ) : eval χ (twist η n)=tensor η χ (n:ZMod (d*p)) := by
  simp only [twist,map_mul,eval_c,var_eq,natValue]

theorem inv_eq (χ : DirichletCharacter ℂ p) (n : ℕ) : eval χ (invTwist η n)=(tensor η χ)⁻¹ (n:ZMod (d*p)) := by
  simp only [invTwist,map_mul,eval_c,bar_eq,ThetaCoprimeCharacterTensor.inv,natValue,←MulChar.star_apply'];rfl

theorem local_eq (χ : DirichletCharacter ℂ p) {l : ℕ} (h : l.Prime) (hl : l < p) :
    eval χ (localFactor η l)=factor (tensor η χ) l := by
  by_cases e : l=2
  · simp [localFactor,factor,e]
  have nd : ¬l∣p := fun hd => ((Nat.dvd_prime Fact.out).mp hd).elim h.ne_one hl.ne
  have iff : l∣d*p ↔ l∣d := by rw [h.dvd_mul];simp [nd]
  by_cases hd : l∣d
  · simp [localFactor,factor,e,hd,iff]
  · simp [localFactor,factor,e,hd,iff,inv_eq,twist_eq,eval_c,ThetaDirichletRows.symbol,div_eq_mul_inv]

theorem evaluate (χ : DirichletCharacter ℂ p) {M T : ℕ} (ht : T ≤ p) :
    eval χ (model η M T)=truncated M T (tensor η χ) := by
  have W : eval χ (∑ n∈range T,(∏ l∈n.primeFactors,localFactor η l)*c ((n:ℂ)^2)⁻¹)=
      ∑ n∈range T,weight (tensor η χ) n := by
    simp only [map_sum,map_mul,map_prod,eval_c,weight,div_eq_mul_inv]
    apply sum_congr rfl;intro n hn;congr 1;apply prod_congr rfl
    intro l hl;exact local_eq η χ (Nat.prime_of_mem_primeFactors hl) ((Nat.le_of_mem_primeFactors hl).trans_lt ((mem_range.mp hn).trans_le ht))
  simp only [model,truncated,map_mul,map_pow,map_sub,map_ofNat,W,map_sum,twist_eq,eval_c,poly,div_eq_mul_inv,Nat.cast_ofNat]

#print axioms local_eq
#print axioms evaluate
end
end Arxiv.«2501.03234».ThetaTwistedAmplitudePolynomial
