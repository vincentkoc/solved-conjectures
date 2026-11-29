import HosoyaFrequencyAlgebra

/-! Encode a finite set of frequencies as exponents of a polynomial. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

def encode (w : K → ℕ) (z : K) : FrequencyAlgebra K →+ K[X] :=
  MonoidAlgebra.liftNC ((C.comp (evalRingHom z)).toAddMonoidHom) (fun a => X^(w a))

@[simp] theorem encode_single (w : K → ℕ) (z a : K) (p : K[X]) :
    encode w z (MonoidAlgebra.single a p) = C (p.eval z)*X^(w a) := by
  simp [encode]

theorem encode_product (F G : FrequencyAlgebra K) (w t : K → ℕ) (z : K)
    (sum : ∀ a ∈ F.coeff.support, ∀ b ∈ G.coeff.support, t (a*b)=w a+w b) :
    encode t z (F*G) = encode w z F*encode w z G := by
  classical
  conv_lhs => rw [←F.sum_coeff_single,←G.sum_coeff_single]
  conv_rhs => rw [←F.sum_coeff_single,←G.sum_coeff_single]
  simp only [Finsupp.sum,Finset.sum_mul,Finset.mul_sum,map_sum,MonoidAlgebra.single_mul_single,
    encode_single,Polynomial.eval_mul,map_mul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [sum b hb a ha,pow_add]
  ring

theorem encode_coeff (F : FrequencyAlgebra K) (w : K → ℕ) (z : K)
    (inj : Set.InjOn w (F.coeff.support : Set K)) {a : K} (ha : a ∈ F.coeff.support) :
    (encode w z F).coeff (w a) = (F.coeff a).eval z := by
  classical
  conv_lhs => rw [←F.sum_coeff_single]
  simp only [Finsupp.sum,map_sum,encode_single,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single_of_mem a ha]
  · simp
  · intro b hb ne
    simp [(inj.ne hb ha ne).symm]

theorem singleton_of_encoded_monomial (F : FrequencyAlgebra K) (w : K → ℕ) (z : K)
    (inj : Set.InjOn w (F.coeff.support : Set K))
    (active : ∀ a ∈ F.coeff.support, (F.coeff a).eval z ≠ 0)
    {k : ℕ} {c : K} (mono : encode w z F = C c * X^k) :
    ∀ a ∈ F.coeff.support, ∀ b ∈ F.coeff.support, a=b := by
  classical
  have weight {a : K} (ha : a ∈ F.coeff.support) : w a=k := by
    by_contra ne
    apply active _ ha
    rw [←encode_coeff F w z inj ha,mono,coeff_C_mul_X_pow]
    simp [ne]
  exact fun a ha b hb => inj ha hb ((weight ha).trans (weight hb).symm)

#print axioms encode_product
#print axioms singleton_of_encoded_monomial
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
