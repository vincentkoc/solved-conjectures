import HosoyaSplitRadicalSplittingData
import HosoyaMixedConductorDegrees
import HosoyaGoldenPhaseDegree

/-! Absolute degrees of the rational complete-splitting tests for split primes. -/

namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Polynomial IsCyclotomicExtension HosoyaEvenRadicals HosoyaRadicalClasses HosoyaRadicalDegrees
noncomputable section

private theorem reciprocal_units : A≠0 ∧ B≠0 := by
  have unit (b : Bool) := left_ne_zero_of_mul (ne_zero_of_eq_one (QuinticTests.torus_pair torus_coordinates.1 b).2)
  rw [←torus_coordinates.2.1,←torus_coordinates.2.2]
  exact ⟨unit false,unit true⟩

theorem testField_degree {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    let n := i*j
    let c := (if 4∣n then 2 else 1)*(if Even i ∧ 11∣n then 2 else 1)*(if 5∣n then 2 else 1)
    Module.finrank ℚ (TestField n i)*c=2*i^2*j*n.totient := by
  let n := i*j
  have hn : 0 < n := Nat.mul_pos hi hj
  let E := CyclotomicField n Golden
  let a := algebraMap Golden E A
  let b := algebraMap Golden E B
  let P : E[X] := (X^n-C a)*(X^i-C b)
  let L := P.SplittingField
  let T := TestField n i
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (n:Golden) := ⟨by exact_mod_cast hn.ne'⟩
  let : IsCyclotomicExtension {n} Golden E := CyclotomicField.isCyclotomicExtension n Golden
  let : FiniteDimensional Golden E := IsCyclotomicExtension.finiteDimensional {n} Golden E
  let : FiniteDimensional ℚ E := Module.Finite.trans Golden E
  let : FiniteDimensional ℚ L := Module.Finite.trans E L
  obtain ⟨z,pz⟩ := exists_isPrimitiveRoot Golden E (Set.mem_singleton n) hn.ne'
  have sn : n=j*i := Nat.mul_comm i j
  obtain ⟨r,s,ra,sb,_⟩ := unequal_root_generators hn hi pz (pz.pow hn sn)
    ((_root_.map_ne_zero (algebraMap Golden E)).mpr reciprocal_units.1)
    ((_root_.map_ne_zero (algebraMap Golden E)).mpr reciprocal_units.2)
  let f : Golden →ₐ[ℚ] L := ((algebraMap E L).comp (algebraMap Golden E)).toRatAlgHom
  have spL := (tests_split_iff (K:=L) hi hj).mpr
    ⟨f,algebraMap E L z,r,s,pz.map_of_injective (algebraMap E L).injective,ra,sb⟩
  have maps : (rationalProduct (tests ℤ n i)).SplittingField →ₐ[ℚ] L :=
    SplittingField.lift _ (by
      unfold rationalProduct
      rw [Polynomial.map_prod]
      apply Splits.prod
      intro t _
      rw [tests_map,tests_map]
      exact spL t)
  have tl : Module.finrank ℚ T≤Module.finrank ℚ L :=
    LinearMap.finrank_le_finrank_of_injective (f:=maps.toLinearMap) maps.injective
  obtain ⟨g,w,u,v,pw,ua,vb⟩ := split_data hi hj (testField_splits hn hi)
  let : Algebra Golden T := g.toRingHom.toAlgebra
  let : IsSplittingField Golden E (cyclotomic n Golden) := splitting_field_cyclotomic n Golden E
  let e : E →ₐ[Golden] T := IsSplittingField.lift E (cyclotomic n Golden) (by
    rw [map_cyclotomic]; exact testField_splits hn hi 0)
  let : Algebra E T := e.toRingHom.toAlgebra
  let k : L →ₐ[E] T := SplittingField.lift P (by
    change (((X^n-C a)*(X^i-C b)).map e.toRingHom).Splits
    simp only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
    apply Splits.mul
    · apply X_pow_sub_C_splits_of_isPrimitiveRoot pw (α:=u)
      exact ua.trans (e.commutes A).symm
    · apply X_pow_sub_C_splits_of_isPrimitiveRoot (pw.pow hn sn) (α:=v)
      exact vb.trans (e.commutes B).symm)
  let kr := k.toRingHom.toRatAlgHom
  have lt : Module.finrank ℚ L≤Module.finrank ℚ T :=
    LinearMap.finrank_le_finrank_of_injective (f:=kr.toLinearMap) kr.injective
  have eq := le_antisymm tl lt
  have rel := mixed_relative_degree hi hj
  change Module.finrank E L*((if 4∣n then 2 else 1)*(if Even i ∧ 11∣n then 2 else 1))=n*i at rel
  have phase := golden_phase_degree hn
  change Module.finrank ℚ E=(if 5∣n then 1 else 2)*n.totient at phase
  have rel' : Module.finrank E L*((if 4∣n then 2 else 1)*(if Even i ∧ 11∣n then 2 else 1))=i^2*j :=
    rel.trans (by dsimp [n]; ring)
  change Module.finrank ℚ T*(((if 4∣n then 2 else 1)*(if Even i ∧ 11∣n then 2 else 1))*(if 5∣n then 2 else 1))=2*i^2*j*n.totient
  rw [eq,←Module.finrank_mul_finrank ℚ E L,phase]
  by_cases five : 5∣n <;> simp only [five,if_true,if_false,one_mul,mul_one] <;>
    nlinarith only [congrArg (fun x => 2*n.totient*x) rel']

#print axioms testField_degree
end
end Arxiv.«2211.10788».HosoyaSplitDensity
