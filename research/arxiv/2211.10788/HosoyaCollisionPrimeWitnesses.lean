import HosoyaCollisionDifference
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.ZMod.Basic

/-! One monic irreducible polynomial supplies collision primes for any nonlinear index polynomial. -/
namespace Arxiv.«2211.10788».PolynomialPrimeSupport
open Polynomial
noncomputable section

private theorem monic_irreducible_divisor (B : ℤ[X]) (mon : B.Monic) (pos : 0 < B.natDegree) :
    ∃ A : ℤ[X], A.Monic ∧ Irreducible A ∧ A∣B := by
  classical
  let good (d : ℕ) := ∃ A : ℤ[X], A.Monic ∧ A∣B ∧ 0 < A.natDegree ∧ A.natDegree=d
  have ex : ∃ d,good d := ⟨_,B,mon,dvd_rfl,pos,rfl⟩
  obtain ⟨A,ha,dv,ad,da⟩ := Nat.find_spec ex
  refine ⟨A,ha,ha.irreducible_iff_natDegree.mpr ⟨?_,?_⟩,dv⟩
  · rintro rfl;simp at ad
  · intro C D hc hd eq
    have add := congrArg natDegree eq
    rw [hc.natDegree_mul hd] at add
    by_contra! both
    have hcB : C∣B := (eq ▸ dvd_mul_right C D).trans dv
    have small := Nat.find_min' ex (show good C.natDegree from ⟨C,hc,hcB,by omega,rfl⟩)
    omega

theorem collision_witness (P : ℤ[X]) (hd : 2≤P.natDegree) :
    ∃ (A : ℤ[X]) (B : ℕ), A.Monic ∧ Irreducible (A.map (algebraMap ℤ ℚ)) ∧
    ∀ (q : ℕ) [Fact q.Prime], B < q → ∀ y : ZMod q, A.eval₂ (Int.castRingHom _) y=0 →
      ∃ x : ZMod q, P.eval₂ (Int.castRingHom _) (x+1)=P.eval₂ (Int.castRingHom _) x := by
  let F := difference P
  have deg := difference_degree hd
  have nz : F≠0 := ne_zero_of_natDegree_gt deg
  obtain ⟨A,mon,irr,dvd⟩ := monic_irreducible_divisor F.integralNormalization
    (F.monic_integralNormalization nz) (by simpa using deg)
  refine ⟨A,F.leadingCoeff.natAbs,mon,(IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp irr,?_⟩
  intro q _ big y hy
  let f := Int.castRingHom (ZMod q)
  have lc : f F.leadingCoeff≠0 := by
    intro h
    have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd F.leadingCoeff q).mp h
    exact (leadingCoeff_ne_zero.mpr nz) (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by simpa using big))
  let x := y/f F.leadingCoeff
  refine ⟨x,?_⟩
  have root : F.integralNormalization.eval₂ f y=0 := by
    obtain ⟨D,eq⟩ := dvd
    rw [eq,eval₂_mul,hy,zero_mul]
  have e := F.integralNormalization_eval₂_leadingCoeff_mul deg f x
  rw [show f F.leadingCoeff*x=y by dsimp [x];field_simp,root] at e
  have eq := (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ lc)
  exact sub_eq_zero.mp ((difference_value P x).symm.trans eq)

#print axioms collision_witness
end
end Arxiv.«2211.10788».PolynomialPrimeSupport
