import HosoyaMixedConductorDegrees
import HosoyaReciprocalRadicalDegrees
import HosoyaGoldenPhaseDegree
import HosoyaLagariasEvenFields

/-! The degrees of all fields F_(i,j) in Moree and Stevenhagen, Lemma 4.1. -/

namespace Arxiv.«2211.10788».HosoyaRadicalDegrees
open Polynomial IsCyclotomicExtension HosoyaRadicalClasses HosoyaEvenRadicals
noncomputable section

/-- Relative and absolute versions of the Lagarias field degree formula.
The factor at eleven is present exactly when the short order is even and
eleven divides the full conductor. -/
theorem lagarias_all_mixed_degrees {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    let n := i*j
    let E := CyclotomicField n Golden
    let f := algebraMap Golden E
    let L := ((X^n-C (f lagariasRootQuotient))*(X^i-C (f lagariasInitialQuotient))).SplittingField
    let c := (if 4∣n then 2 else 1)*(if Even i ∧ 11∣n then 2 else 1)
    Module.finrank E L*c = i^2*j ∧
      Module.finrank ℚ L*(c*(if 5∣n then 2 else 1)) = 2*i^2*j*n.totient := by
  let n := i*j
  let E := CyclotomicField n Golden
  let f := algebraMap Golden E
  let L := ((X^n-C (f lagariasRootQuotient))*(X^i-C (f lagariasInitialQuotient))).SplittingField
  let c := (if 4∣n then 2 else 1)*(if Even i ∧ 11∣n then 2 else 1)
  have hn : 0 < n := Nat.mul_pos hi hj
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (n:Golden) := ⟨by exact_mod_cast hn.ne'⟩
  let : IsCyclotomicExtension {n} Golden E := CyclotomicField.isCyclotomicExtension n Golden
  let : FiniteDimensional Golden E := IsCyclotomicExtension.finiteDimensional {n} Golden E
  let : FiniteDimensional ℚ E := Module.Finite.trans Golden E
  obtain ⟨z,pz⟩ := exists_isPrimitiveRoot Golden E (Set.mem_singleton n) hn.ne'
  obtain ⟨w,wa,wb,_,_⟩ := place_eleven
  have na : A≠0 := fun h => wa (by rw [h,map_zero])
  have nb : B≠0 := fun h => wb (by rw [h,map_zero])
  let degree := fun x y : E => Module.finrank E ((X^n-C x)*(X^i-C y)).SplittingField
  have same : Module.finrank E L=degree (f A) (f B) := by
    change degree (f lagariasRootQuotient) (f lagariasInitialQuotient)=_
    rw [quotient_coordinates.1,quotient_coordinates.2,map_inv₀ f A,map_inv₀ f (A*B),map_mul f]
    exact mixed_reciprocal_degree hi hj rfl pz ((_root_.map_ne_zero f).mpr na) ((_root_.map_ne_zero f).mpr nb)
  have rel : Module.finrank E L*c=i^2*j := by
    rw [same]
    have d := mixed_relative_degree hi hj
    change degree (f A) (f B)*c=(i*j)*i at d
    exact d.trans (by ring)
  have phase := golden_phase_degree hn
  change Module.finrank ℚ E=(if 5∣n then 1 else 2)*n.totient at phase
  refine ⟨rel,?_⟩
  change Module.finrank ℚ L*(c*(if 5∣n then 2 else 1))=2*i^2*j*n.totient
  rw [←Module.finrank_mul_finrank ℚ E L,phase]
  by_cases h : 5∣n <;> simp only [h,if_true,if_false,one_mul,mul_one] <;>
    nlinarith only [congrArg (fun s => 2*n.totient*s) rel]

end
end Arxiv.«2211.10788».HosoyaRadicalDegrees

#print axioms Arxiv.«2211.10788».HosoyaRadicalDegrees.lagarias_all_mixed_degrees
