import CunninghamJonesJointPencilDegree
import CunninghamJonesRadicalSubstitution

/-! A single coefficient family specializes to all specified even shifts of the actual Jones exponent. -/
namespace CunninghamChain.JonesJointFields
open Polynomial JonesMonodromy
noncomputable section

def shiftedPencil (n k : ℕ) : ℚ[X][X] :=
  (geom ℚ n).map C-C (C (1/3:ℚ)+C ((4:ℚ)^k*(-(2/3:ℚ)))*X)

def shiftedBank (n : ℕ) (A : Finset ℕ) : ℚ[X][X] := ∏ k∈A,shiftedPencil n k

theorem specialized_shift {t : ℕ} (odd : Odd t) (n k : ℕ) :
    (shiftedPencil n k).map (evalRingHom ((2:ℚ)^t))=
      (jonesSumPolynomial (jonesConstant (t+2*k)) n).map (Int.castRingHom ℚ) := by
  have ot : Odd (t+2*k) := odd.add_even (even_two.mul_right k)
  have pwr : (2:ℚ)^(t+2*k)=4^k*2^t := by rw [pow_add,pow_mul];norm_num;ring
  have id := odd_constant_identity ot
  rw [pwr] at id
  have val : (1/3:ℚ)+4^k*(-(2/3:ℚ))*2^t=1-(jonesConstant (t+2*k):ℚ) := by linarith
  have c : (evalRingHom ((2:ℚ)^t)).comp C=RingHom.id ℚ := by ext a;simp
  simp only [shiftedPencil,Polynomial.map_sub,Polynomial.map_map,c,Polynomial.map_id,Polynomial.map_C]
  rw [jones_map_as_geom]
  simp only [coe_evalRingHom,eval_add,eval_C,eval_mul,eval_X,val,map_sub,map_one]
  ring

theorem geometric_shift (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    rationalFibre K 1 (shiftedPencil n k)=pencil (geom K n) ((3:K)⁻¹) (4^k*(-(2/3:K))) := by
  let h := coefficientCover K 1
  have c : h.comp C=(RatFunc.C : K →+* RatFunc K).comp (algebraMap ℚ K) := by
    apply RingHom.ext
    intro a
    rw [RingHom.comp_apply,show h (C a)=algebraMap ℚ (RatFunc K) a from coefficientCover_C 1 a]
    exact (IsScalarTower.algebraMap_apply ℚ K (RatFunc K) a)
  change (shiftedPencil n k).map h=_
  simp only [shiftedPencil,pencil,Polynomial.map_sub,Polynomial.map_map,c,Polynomial.map_C]
  rw [←Polynomial.map_map,map_geom]
  congr 2
  simp only [map_add,map_mul,show ∀ a : ℚ, h (C a)=algebraMap ℚ (RatFunc K) a from coefficientCover_C 1,
    show h X=RatFunc.X^1 from coefficientCover_X 1,pow_one,map_div₀,map_pow,map_neg,map_ofNat,map_one,map_inv₀]
  ring

theorem geometric_bank (K : Type*) [Field K] [CharZero K] (n : ℕ) (A : Finset ℕ) :
    rationalFibre K 1 (shiftedBank n A)=pencils (geom K n) ((3:K)⁻¹) (-(2/3:K)) A := by
  unfold rationalFibre shiftedBank pencils
  rw [Polynomial.map_prod]
  exact Finset.prod_congr rfl (fun k _ => geometric_shift K n k)

theorem specialized_bank {t : ℕ} (odd : Odd t) (n : ℕ) (A : Finset ℕ) :
    (shiftedBank n A).map (evalRingHom ((2:ℚ)^t))=
      ∏ k∈A,(jonesSumPolynomial (jonesConstant (t+2*k)) n).map (Int.castRingHom ℚ) := by
  simp only [shiftedBank,Polynomial.map_prod,specialized_shift odd]

#print axioms geometric_bank
#print axioms specialized_bank
end
end CunninghamChain.JonesJointFields
