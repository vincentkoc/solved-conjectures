import CunninghamJonesShiftedParameterBank
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! A signed resultant specializes to the discriminant of each monic Jones polynomial. -/
namespace CunninghamChain.JonesDiscriminantRank
open Polynomial JonesMonodromy JonesJointFields
open scoped Polynomial
noncomputable section

def signedResultant {R : Type*} [CommRing R] (n : ℕ) (f : R[X]) : R :=
  (-1)^(n*(n-1)/2)*resultant f.derivative f (n-1) n

theorem signed_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (f : R[X]) :
    signedResultant n (f.map φ)=φ (signedResultant n f) := by
  simp only [signedResultant,map_mul,map_pow,map_neg,map_one]
  rw [Polynomial.derivative_map f φ,resultant_map_map]

theorem signed_eq_discr {R : Type*} [CommRing R] {f : R[X]} {n : ℕ}
    (mon : f.Monic) (deg : f.natDegree=n) (hn : 0 < n) : signedResultant n f=f.discr := by
  have e : Even ((n-1)*n) := by
    obtain ⟨j,h⟩|⟨j,h⟩ := Nat.even_or_odd n
    · exact (show Even n from ⟨j,h⟩).mul_left _
    · exact (show Even (n-1) from ⟨j,by omega⟩).mul_right _
  have pos : 0 < f.degree := natDegree_pos_iff_degree_pos.mp (deg.trans_gt hn)
  rw [signedResultant,resultant_comm f.derivative f (n-1) n,e.neg_one_pow,one_mul,
    ←deg,resultant_deriv pos,mon.leadingCoeff,mul_one]
  rcases neg_one_pow_eq_or R (f.natDegree*(f.natDegree-1)/2) with h|h <;> rw [h] <;> ring

def parameterDisc (n k : ℕ) : ℚ[X] := signedResultant n (shiftedPencil n k)

theorem actual_disc {t : ℕ} (odd : Odd t) (n k : ℕ) :
    (parameterDisc n k).eval ((2:ℚ)^t)=
      (signedResultant n (jonesSumPolynomial (jonesConstant (t+2*k)) n):ℤ) := by
  rw [parameterDisc,←coe_evalRingHom,←signed_map,specialized_shift odd,signed_map]
  rfl

theorem complex_pencil (n k : ℕ) (u : ℂ) :
    (shiftedPencil n k).map (eval₂RingHom (algebraMap ℚ ℂ) u)=
    geom ℂ n-C ((3:ℂ)⁻¹+(4:ℂ)^k*(-(2/3:ℂ))*u) := by
  have comp : (eval₂RingHom (algebraMap ℚ ℂ) u).comp C=algebraMap ℚ ℂ := by ext a;simp
  simp only [shiftedPencil,Polynomial.map_sub,Polynomial.map_map,comp,map_geom,Polynomial.map_C]
  congr 1
  simp [div_eq_mul_inv]

theorem critical_eval {p : ℂ[X]} {n : ℕ} (deg : p.natDegree=n) (v : ℂ) :
    signedResultant n (p-C v)=(-1)^(n*(n-1)/2)*p.derivative.leadingCoeff^n*
      (p.derivative.roots.map (fun c => p.eval c-v)).prod := by
  have dd : p.derivative.natDegree=n-1 := by rw [natDegree_derivative,deg]
  have gd : (p-C v).natDegree≤n := by simp [natDegree_sub_C,deg]
  rw [signedResultant,derivative_sub,derivative_C,sub_zero,←dd,
    resultant_eq_prod_eval _ _ n gd (IsAlgClosed.splits _)]
  simp only [eval_sub,eval_C,mul_assoc]

theorem complex_disc_eval (n k : ℕ) (u : ℂ) :
    ((parameterDisc n k).map (algebraMap ℚ ℂ)).eval u=
      (-1)^(n*(n-1)/2)*(geom ℂ n).derivative.leadingCoeff^n*
        ((geom ℂ n).derivative.roots.map (fun c =>
          (geom ℂ n).eval c-((3:ℂ)⁻¹+4^k*(-(2/3:ℂ))*u))).prod := by
  rw [eval_map,parameterDisc]
  change (eval₂RingHom (algebraMap ℚ ℂ) u) (signedResultant n (shiftedPencil n k))=_
  rw [←signed_map,complex_pencil,critical_eval (geom_shape n).2]

#print axioms actual_disc
#print axioms complex_disc_eval
end
end CunninghamChain.JonesDiscriminantRank
