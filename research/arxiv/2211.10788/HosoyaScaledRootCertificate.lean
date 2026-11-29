import HosoyaBudgetedResidues
import HosoyaPrimeParameterCriterion

/-! Scaling by a divisor preserves unit solutions at coprime moduli.
A Bézout constant for the scaled polynomial gives a finite test at the rest. -/
namespace Arxiv.«2211.10788».FactorBudget
open Polynomial PrimeFibre
noncomputable section

theorem scale_bezout {g : ℤ[X]} {D : ℕ} (h : BezoutValue g (D:ℤ)) (d : ℕ) :
    BezoutValue (scale g d) ((d*D:ℕ):ℤ) := by
  obtain ⟨A,B,eq⟩ := h
  let u : ℤ[X] := C (d:ℤ)*X
  have comp := congrArg (fun p : ℤ[X] => p.comp u) eq
  simp only [add_comp,mul_comp,C_comp] at comp
  refine ⟨C (d:ℤ)*A.comp u,B.comp u,?_⟩
  change g.comp u*(C (d:ℤ)*A.comp u)+(g.comp u).derivative*B.comp u=_
  rw [derivative_comp]
  have der : u.derivative=C (d:ℤ) := derivative_C_mul_X _
  rw [der,Nat.cast_mul,C_mul,←comp]
  ring

theorem unit_scale_of_coprime {g : ℤ[X]} {d m : ℕ} (cp : d.Coprime m) (hit : UnitRoot g m) :
    UnitRoot (scale g d) m := by
  obtain ⟨u,v,bez⟩ := cp.isCoprime
  obtain ⟨a,au,root⟩ := hit
  have iu : IsCoprime u (m:ℤ) := ⟨d,v,by linear_combination bez⟩
  have cl : (d:ℤ)*(u*a) ≡ a [ZMOD m] :=
    Int.modEq_iff_dvd.mpr ⟨v*a,by linear_combination -a*bez⟩
  refine ⟨u*a,iu.mul_left au,?_⟩
  rw [eval_scale]
  exact Int.modEq_zero_iff_dvd.mp ((polynomial_congr g cl).trans (Int.modEq_zero_iff_dvd.mpr root))

theorem scaled_roots_of_certificate {g : ℤ[X]} (hm : g.Monic) (degree : 0<g.natDegree)
    (sep : (g.map (Int.castRingHom ℚ)).Separable) (c : g.eval 0≠0)
    (cover : coversRoots g) {d : ℕ} (dp : 0<d)
    (hit : finiteUnitRoot (scale g d) ((d*badModulus g)^3)) : PrimeIntersective (scale g d) := by
  have bp := Nat.mul_pos dp (badModulus_pos sep c)
  apply (bezout_local_test bp (scale_bezout (badModulus_bezout degree) d)).mpr
  refine ⟨(finite_unit_root_iff _ (pow_pos bp _)).mp hit,?_⟩
  intro p prime good
  have pd : ¬p∣d := fun h => good (dvd_mul_of_dvd_left h _)
  have pb : ¬p∣badModulus g := fun h => good (dvd_mul_of_dvd_right h _)
  exact unit_scale_of_coprime (prime.coprime_iff_not_dvd.mpr pd).symm
    (unit_root_of_group_cover hm degree sep cover prime pb)

#print axioms scale_bezout
#print axioms scaled_roots_of_certificate
end
end Arxiv.«2211.10788».FactorBudget
