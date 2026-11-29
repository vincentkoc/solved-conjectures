import Green33ExceptionalScalarOrbit
import Green33FiniteFieldOrbitTransfer

/-! The periodicity test for scalars controls every split element of a
commutative algebra over the field of 487 elements. -/
namespace Green33ExceptionalOrder
open Polynomial
open scoped Polynomial
variable {R:Type} [CommRing R] [Algebra K R]

private noncomputable def orbitPoly : ℕ → K[X]
  | 0 => X
  | n+1 => 20-(orbitPoly n)^2

private theorem orbit_aeval (n:ℕ) (x:R) : aeval x (orbitPoly n)=step^[n] x := by
  induction n with
  | zero => simp [orbitPoly]
  | succ n ih => simp [orbitPoly,Function.iterate_succ_apply',step,ih]; exact map_ofNat (aeval x) 20

theorem fixed_algebra (x:R) (split : x^487=x) (orbit : step^[81] x=x) : step x=x := by
  have s : x^Fintype.card K=x := by simpa [K,ZMod.card] using split
  have root : aeval x (orbitPoly 81-X)=0 := by simp [orbit_aeval,orbit]
  have test := transfer (orbitPoly 81-X) (orbitPoly 1-X) x s root (by
    intro a h
    have conv (n:ℕ) : (orbitPoly n).eval a=step^[n] a := by
      simpa only [aeval_def,Algebra.algebraMap_self,eval₂_id] using (orbit_aeval n a)
    simp only [eval_sub,eval_X,conv,sub_eq_zero] at h ⊢
    exact fixed_scalar a h)
  simpa only [map_sub,aeval_X,orbit_aeval,Function.iterate_one,sub_eq_zero] using test

#print axioms fixed_algebra
end Green33ExceptionalOrder
