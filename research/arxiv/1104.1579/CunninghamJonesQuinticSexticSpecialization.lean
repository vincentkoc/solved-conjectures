import CunninghamJonesQuinticFactorDegrees
import CunninghamJonesQuinticNormIdentity
import CunninghamJonesQuinticLargeParameterBounds

/-! Degrees supplied by a root of the Jones sextic in an arbitrary
number field, using either the archimedean bound or a finite-field test. -/
namespace CunninghamChain.QuinticRunge
open Polynomial Module
noncomputable section

def sexticP {K : Type*} [CommRing K] (m : K) : K[X] := coeffPoly (resolventData.map (baseValue m))

theorem sextic_monic {K : Type*} [CommRing K] [Nontrivial K] (m : K) : (sexticP m).Monic := by
  unfold sexticP coeffPoly resolventData
  simp only [List.map_cons,List.map_nil,horner,baseValue,Int.cast_one,map_one,mul_zero,add_zero]
  monicity!

theorem sextic_degree {K : Type*} [CommRing K] [Nontrivial K] (m : K) : (sexticP m).natDegree=6 := by
  unfold sexticP coeffPoly resolventData
  simp only [List.map_cons,List.map_nil,horner,baseValue,Int.cast_one,map_one,mul_zero,add_zero]
  compute_degree!

theorem map_horner {R S A : Type*} [CommRing R] [CommRing S] (f : R→+*S) (v : A→R) (x : R) (l : List A) :
    f (horner v x l)=horner (fun a => f (v a)) (f x) l := by
  induction l with
  | nil => simp [horner]
  | cons a l ih => simp [horner,ih]

theorem base_change {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (m : R) (l : List ℤ) :
    f (baseValue m l)=baseValue (f m) l := by simp [baseValue,map_horner]

theorem sextic_map {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (m : R) :
    (sexticP m).map f=sexticP (f m) := by
  have all (l : List (List ℤ)) : (coeffPoly (l.map (baseValue m))).map f=coeffPoly (l.map (baseValue (f m))) := by
    induction l with
    | nil => simp [coeffPoly,horner]
    | cons a l ih =>
      change (C (baseValue m a)+X*coeffPoly (l.map (baseValue m))).map f=_
      rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,ih,base_change f]
      rfl
  exact all _

theorem sextic_aeval {K : Type*} [Field K] [CharZero K] (m : ℤ) (z : K) :
    aeval z (sexticP m)=horner (baseValue (m:K)) z resolventData := by
  rw [←eval_map_algebraMap, sextic_map]
  change (coeffPoly _).eval z=_
  rw [coeffPoly_eval]
  change horner id z (resolventData.map (baseValue (m:K)))=_
  have mapVal (l : List (List ℤ)) : horner id z (l.map (baseValue (m:K)))=horner (baseValue (m:K)) z l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons,horner,id_eq,ih]
  exact mapVal _

private theorem mapped_norm_eval {K : Type*} [Field K] [CharZero K] (m : ℤ) (z : K) :
    aeval z ((transformedPoly m).map (Int.castRingHom ℚ)) =
      horner (baseValue (m:K)) z normData := by
  have coeff (l : List ℤ) : (algebraMap ℤ K) (horner id m l)=baseValue (m:K) l := map_horner (Int.castRingHom K) id m l
  change aeval z ((transformedPoly m).map (algebraMap ℤ ℚ))=_
  rw [aeval_map_algebraMap]
  simp only [transformedPoly,six,map_add,map_mul,map_pow,aeval_X,aeval_C,coeff,
    normData,horner,baseValue,Int.cast_one,mul_zero,add_zero]
  ring

theorem six_dvd_from_large_resolvent {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]
    {m : ℤ} (big : cutoff ≤ m) {y : K} (hy : horner (baseValue (m:K)) y resolventData=0) :
    6 ∣ finrank ℚ K := by
  let z := horner (baseValue (m:K)) y transformData
  have hz : aeval z ((transformedPoly m).map (Int.castRingHom ℚ))=0 :=
    (mapped_norm_eval m z).trans (norm_identity _ _ hy)
  have mon : (transformedPoly m).Monic := six_monic ..
  have deg : (transformedPoly m).natDegree=6 := six_degree ..
  have eq := minpoly.eq_of_irreducible_of_monic (transformed_irreducible big) hz (mon.map _)
  have h := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R:=ℚ) z)
  rwa [←eq,mon.natDegree_map,deg] at h

#print axioms six_dvd_from_large_resolvent
end
end CunninghamChain.QuinticRunge
