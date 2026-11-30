import CunninghamJonesFullPullbackGroup

/-! Every power cover is a coefficient embedding of the first rational-function fibre. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial IntermediateField
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def coefficientCover (K : Type*) [Field K] [CharZero K] (d : ℕ) : ℚ[X] →+* RatFunc K :=
  (algebraMap K[X] (RatFunc K)).comp (raiseParameter K d)

def rationalFibre (K : Type*) [Field K] [CharZero K] (d : ℕ) (f : ℚ[X][X]) :=
  f.map (coefficientCover K d)

theorem coefficientCover_X (d : ℕ) : coefficientCover K d X=RatFunc.X^d := by
  simp [coefficientCover,raiseParameter,RatFunc.algebraMap_X]

theorem coefficientCover_C (d : ℕ) (v : ℚ) :
    coefficientCover K d (C v)=algebraMap ℚ (RatFunc K) v := by
  simp [coefficientCover,raiseParameter,RatFunc.algebraMap_C]

def powerHom (K : Type*) [Field K] (d : ℕ) (hd : 0<d) : RatFunc K →ₐ[K] RatFunc K :=
  (baseField ((X : K[X])^d)).val.comp (polynomialParameterEquiv (X^d) (by simpa using hd)).toAlgHom

omit [CharZero K] in
theorem powerHom_X {d : ℕ} (hd : 0<d) : powerHom K d hd RatFunc.X=RatFunc.X^d := by
  simp [powerHom,polynomialParameterEquiv,RatFunc.algEquivOfTranscendental_X,parameter,RatFunc.algebraMap_X]

theorem rationalFibre_power (f : ℚ[X][X]) {d : ℕ} (hd : 0<d) :
    (rationalFibre K 1 f).map (powerHom K d hd).toRingHom=rationalFibre K d f := by
  unfold rationalFibre
  rw [Polynomial.map_map]
  congr 1
  apply Polynomial.ringHom_ext
  · intro q
    rw [RingHom.comp_apply,coefficientCover_C,coefficientCover_C]
    exact RingHom.congr_fun (RingHom.ext_rat ((powerHom K d hd).toRingHom.comp (algebraMap ℚ (RatFunc K))) (algebraMap ℚ (RatFunc K))) q
  · simp [coefficientCover_X,powerHom_X]

def monicJonesFamily (n : ℕ) : ℚ[X][X] := C (C (2/3:ℚ))*family ℚ n

theorem monicFamily_as_cover (n d : ℕ) :
    rationalFibre K d (monicJonesFamily n)=normalizedPullback K n d := by
  have actual : rationalFibre K d (family ℚ n)=rationalPullback K n d :=
    (Polynomial.map_map ..).symm
  have unit : (2/3:RatFunc K)*(3/2)=1 := by norm_num
  simp only [monicJonesFamily,rationalFibre,Polynomial.map_mul,Polynomial.map_C,coefficientCover_C]
  rw [show (family ℚ n).map (coefficientCover K d)=rationalPullback K n d from actual,actual_pullback_model,
    ←mul_assoc,←Polynomial.C_mul]
  norm_num

theorem monicFamily_at_odd {t : ℕ} (odd : Odd t) (n : ℕ) :
    (monicJonesFamily n).map (evalRingHom ((2:ℚ)^t)) =
      (jonesSumPolynomial (jonesConstant t) n).map (Int.castRingHom ℚ) := by
  simp only [monicJonesFamily,Polynomial.map_mul,Polynomial.map_C,coe_evalRingHom,eval_C,
    family_at_odd_exponent odd,←mul_assoc,←Polynomial.C_mul]
  norm_num

#print axioms rationalFibre_power
#print axioms monicFamily_as_cover
#print axioms monicFamily_at_odd
end
end CunninghamChain.JonesMonodromy
