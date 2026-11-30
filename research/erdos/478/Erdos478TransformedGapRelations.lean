import Erdos478PolynomialRelationCertificate
import Erdos478AffinePolynomialImages

/-! The certificates for nonconstant polynomial coordinates are nonzero in characteristic zero. -/
namespace Erdos478.PolynomialErasures
open Polynomial LocalSpacing Finset MultiplicativeErasures
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

theorem transformed_relation_nonzero {s d : ℕ} (r k : Fin s → ℕ) (x : Fin s → K)
    (c : Fin (d+1) → ℤ) (positive : 0<(coefficientsPoly c).natDegree)
    (large : ∀ i,6≤k i ∧ 2*d<k i) (sep : ∀ i j,i<j → (k i)^2<k j)
    (roots : ∀ i,aeval (x i) (translatedGap ℚ (r i) (k i))=0)
    (word : Bool) {a : Fin s → ℤ} (nz : a≠0) :
    relationValue word a (fun i => coordinateValue c (x i))≠0 := by
  let P := (coefficientsPoly c).map (Int.castRingHom ℚ)
  have sizes : 0<P.natDegree ∧ P.natDegree≤d := by
    have inj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
    simpa only [P,natDegree_map_eq_of_injective inj] using And.intro positive (coefficientsPoly_degree c)
  cases word with
  | false =>
    intro h
    let A (i : Fin s) : ℚ := a i
    have rel : ∑ i,algebraMap ℚ K (A i)*aeval (x i) P=algebraMap ℚ K (0:ℚ) := by
      change ∑ i,(a i:K)*coordinateValue c (x i)=0 at h
      simpa only [A,P,map_intCast,coordinate_aeval,map_zero] using h
    have zero := (separated_polynomial_affine r k x (fun _ => P) d (fun _ => sizes) large sep roots A 0 rel).1
    apply nz
    funext i
    have eq := congrFun zero i
    exact_mod_cast (show (a i:ℚ)=0 from eq)
  | true =>
    intro h
    have eq := sub_eq_zero.mp h
    have free := separated_polynomial_images r k x (fun _ => P) d (fun _ => sizes) large sep roots
    have same : MultiplicativeErasures.posPart a=MultiplicativeErasures.negPart a := free (by
      simpa only [P,coordinate_aeval] using eq)
    apply nz
    funext i
    have h := congrFun same i
    change (a i).toNat=(-(a i)).toNat at h
    change a i=0
    omega

#print axioms transformed_relation_nonzero
end
end Erdos478.PolynomialErasures
