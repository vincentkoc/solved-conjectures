import HosoyaOddImaginarySign
import HosoyaQuarticPrimeTests

/-! Fixed roots for the quadratic exclusion alongside all odd divisor tests. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Polynomial Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def signProduct {n : ℕ} (h5 : 5∣n) (h11 : 11∣n) (M : Motion n) : ℤ :=
  Layer.cycloChar h5 M.slope*Layer.cycloChar h11 M.slope

theorem signProduct_cases {n : ℕ} (h5 : 5∣n) (h11 : 11∣n) (M : Motion n) :
    signProduct h5 h11 M=1 ∨ signProduct h5 h11 M= -1 := by
  rcases quadraticChar_dichotomy (unitAt h5 M.slope).ne_zero with h|h <;>
    rcases quadraticChar_dichotomy (unitAt h11 M.slope).ne_zero with k|k <;>
    simp [signProduct,Layer.cycloChar,h,k]

def quadForm (b : Bool) := QuarticTests.form ℤ (if b then .eleven else .imaginary)

variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

omit [Algebra ℚ K] in
private theorem quadratic_splits {a x : K} (sq : x^2=a) : (QuarticTests.quadratic a).Splits := by
  have eq : QuarticTests.quadratic a=(X-C x)*(X-C (-x)) := by
    rw [←sq,QuarticTests.quadratic,map_pow,map_neg]; ring
  rw [eq]
  exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)

variable {n : ℕ} [NeZero n] (L : Layer K n) (i : K) (hi : i^2= -1)
def elevenRoot (h11 : 11∣n) := i*QuadraticPeriod.period 11 (L.atDivisor (Nat.div_mul_cancel h11)).z

include hi in
theorem elevenRoot_sq (h11 : 11∣n) : (elevenRoot L i h11)^2=11 := by
  rw [elevenRoot,mul_pow,hi,QuadraticPeriod.eleven_sq (L.atDivisor (Nat.div_mul_cancel h11)).primitive]
  ring

include L i hi in
theorem quad_good (h11 : 11∣n) (b : Bool) :
    CollisionLaw.Good (quadForm b) ∧ ((quadForm b).map (Int.castRingHom K)).Splits := by
  let t : QuarticTests.Test := if b then .eleven else .imaginary
  change CollisionLaw.Good (QuarticTests.form ℤ t) ∧ _
  refine ⟨⟨QuarticTests.form_monic _ _,?_,?_⟩,?_⟩
  · rw [QuarticTests.form_degree]; cases b <;> decide
  · rw [QuarticTests.form_map]; apply QuarticTests.form_separable
    cases b <;> norm_num [t,QuarticTests.regular]
  · unfold quadForm
    rw [QuarticTests.form_map]
    cases b
    · exact quadratic_splits hi
    · exact quadratic_splits (elevenRoot_sq L i hi h11)

theorem quad_gate (h5 : 5∣n) (h11 : 11∣n) (g : Aut K) :
    (0<fixed K (quadForm false) g ∧ fixed K (quadForm true) g=0) ↔
    imaginarySign i hi g=1 ∧ signProduct h5 h11 (L.action g)≠1 := by
  let w := QuadraticPeriod.period 11 (L.atDivisor (Nat.div_mul_cancel h11)).z
  let a := signProduct h5 h11 (L.action g)
  have gw : g w=(a:K)*w := L.eleven_character h5 h11 g
  have w0 : w≠0 := by
    intro zero
    have eq : w^2= -11 := QuadraticPeriod.eleven_sq (L.atDivisor (Nat.div_mul_cancel h11)).primitive
    rw [zero] at eq; norm_num at eq
  have i0 : i≠0 := by intro z; rw [z] at hi; norm_num at hi
  have im := QuarticTests.quad_test g .imaginary (-1) i rfl hi
  have el := QuarticTests.quad_test g .eleven 11 (i*w) rfl (elevenRoot_sq L i hi h11)
  change (0<fixed K (QuarticTests.form ℤ .imaginary) g ∧ fixed K (QuarticTests.form ℤ .eleven) g=0) ↔ _
  rw [im,show fixed K (QuarticTests.form ℤ .eleven) g=0 ↔ ¬0<fixed K (QuarticTests.form ℤ .eleven) g by omega,el,imaginarySign_apply]
  by_cases fix : g i=i
  · simp only [fix,if_true,true_and,map_mul,gw,mul_right_inj' i0]
    change ((a:K)*w≠w) ↔ a≠1
    apply not_congr
    rw [mul_eq_right₀ w0]
    norm_cast
  · simp [fix]

#print axioms quad_good
#print axioms quad_gate
end
end Arxiv.«2211.10788».OddHosoyaAction
