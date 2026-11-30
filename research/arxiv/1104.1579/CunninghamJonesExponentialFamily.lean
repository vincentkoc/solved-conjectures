import CunninghamJonesPowerPullbacks
import CunninghamJonesLinearFactors

/-! Identify the monic binomial model with Jones's actual exponential coefficients. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial Filter
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def family (K : Type*) [Field K] (n : ℕ) : K[X][X] :=
  (exponentialModel K n).map C + C X

def raiseParameter (K : Type*) [Field K] [CharZero K] (d : ℕ) : ℚ[X] →+* K[X] :=
  (compRingHom (X^d)).comp (Polynomial.mapRingHom (algebraMap ℚ K))

theorem map_geom (n : ℕ) : (geom ℚ n).map (algebraMap ℚ K)=geom K n := by
  simp [geom,Polynomial.map_sum]

theorem map_exponentialModel (n : ℕ) : (exponentialModel ℚ n).map (algebraMap ℚ K)=exponentialModel K n := by
  simp [exponentialModel,zeroFibre,map_geom]

theorem family_pullback (n d : ℕ) :
    (family ℚ n).map (raiseParameter K d)=powerPullback K n d := by
  have c : (raiseParameter K d).comp C=C.comp (algebraMap ℚ K) := by ext a;simp [raiseParameter]
  have x : raiseParameter K d X=X^d := by simp [raiseParameter]
  simp only [family,Polynomial.map_add,Polynomial.map_map,Polynomial.map_C,x,c]
  rw [←Polynomial.map_map,map_exponentialModel]
  simp [powerPullback,Bivariate.swap_Y,Bivariate.swap_C,add_comm]

theorem family_degree (n : ℕ) : (family K n).natDegree=n := by
  rw [family,natDegree_add_C,natDegree_map_eq_of_injective C_injective,exponentialModel,
    natDegree_C_mul (by norm_num : (3/2:K)≠0),zeroFibre,natDegree_sub_C,(geom_shape n).2]

theorem jones_map_as_geom (m n : ℕ) :
    (jonesSumPolynomial m n).map (Int.castRingHom ℚ)=geom ℚ n-1+C (m:ℚ) := by
  simp [jonesSumPolynomial,geom,Finset.sum_range_succ',Polynomial.map_sum,add_comm]

theorem odd_constant_identity {t : ℕ} (odd : Odd t) : 3*(jonesConstant t:ℚ)=2*((2:ℚ)^t+1) := by
  have dv : 3∣2^t+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have e := Nat.div_mul_cancel dv
  have identity : 3*jonesConstant t=2*(2^t+1) := by unfold jonesConstant;omega
  exact_mod_cast identity

theorem family_at_odd_exponent {n t : ℕ} (odd : Odd t) :
    (family ℚ n).map (evalRingHom ((2:ℚ)^t))=
      C (3/2:ℚ)*((jonesSumPolynomial (jonesConstant t) n).map (Int.castRingHom ℚ)) := by
  have c : (evalRingHom ((2:ℚ)^t)).comp C=RingHom.id ℚ := by ext a;simp
  simp only [family,Polynomial.map_add,Polynomial.map_map,c,Polynomial.map_id,
    Polynomial.map_C,coe_evalRingHom,eval_X,exponentialModel,zeroFibre,jones_map_as_geom]
  have scalar : (3/2:ℚ)*((jonesConstant t:ℚ)-1)=(2:ℚ)^t-(3/2:ℚ)*3⁻¹ := by
    linarith [odd_constant_identity odd]
  have e := congrArg (C : ℚ → ℚ[X]) scalar
  simp only [map_mul,map_sub,map_one] at e
  linear_combination -e

/-- The one-base specialization statement at 2, supplied in the literature by Dèbes. -/
def unarySpecialization : Prop :=
  ∀ f : ℚ[X][X], 0<f.natDegree →
    (∀ d : ℕ, 0<d → Irreducible (f.map (raiseParameter (AlgebraicClosure ℚ) d))) →
    ∀ᶠ t : ℕ in atTop, Irreducible (f.map (evalRingHom ((2:ℚ)^t)))

theorem eventually_irreducible_of_unary_specialization (specialize : unarySpecialization)
    {n : ℕ} (hn : 0<n) :
    ∀ᶠ t : ℕ in atTop, Odd t →
      Irreducible ((jonesSumPolynomial (jonesConstant t) n).map (Int.castRingHom ℚ)) := by
  have all := specialize (family ℚ n) (by rwa [family_degree]) (fun d hd => by
    rw [family_pullback];exact pullback_irreducible hn hd)
  filter_upwards [all] with t ht ot
  rw [family_at_odd_exponent ot,irreducible_isUnit_mul (isUnit_C.mpr (by norm_num : IsUnit (3/2:ℚ)))] at ht
  exact ht

#print axioms family_at_odd_exponent
#print axioms eventually_irreducible_of_unary_specialization
end
end CunninghamChain.JonesMonodromy
