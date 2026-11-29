import HosoyaBinaryPolynomialFactors
import Mathlib.Algebra.MonoidAlgebra.Lift

/-! Evaluate a finite exponential polynomial by a ring homomorphism. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

abbrev FrequencyAlgebra (K : Type*) [Field K] := MonoidAlgebra K[X] K

def momentHom (n : ℕ) : FrequencyAlgebra K →+* K :=
  MonoidAlgebra.liftNCRingHom (evalRingHom (n:K)) (powMonoidHom n)
    (fun _ _ => Commute.all ..)

omit [CharZero K] in
theorem momentHom_eq (F : FrequencyAlgebra K) (n : ℕ) :
    momentHom n F=polyMoment F.coeff n := by
  conv_lhs => rw [← F.sum_coeff_single]
  simp only [Finsupp.sum,map_sum,momentHom,MonoidAlgebra.liftNCRingHom_single,
    coe_evalRingHom,powMonoidHom_apply]
  simp [polyMoment,Finsupp.sum,mul_comm]

theorem frequency_coefficients {F G : FrequencyAlgebra K}
    (eq : ∀ n : ℕ, momentHom n F=momentHom n G) {u : K} (hu : u≠0) :
    F.coeff u=G.coeff u := by
  apply coefficients_match (u:=u) _ hu
  simpa only [←momentHom_eq] using eq

#print axioms frequency_coefficients
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
