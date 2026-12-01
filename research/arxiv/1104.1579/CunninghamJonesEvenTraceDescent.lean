import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta

/-! Specialization of integral symmetric functions on the roots of a monic polynomial. -/
namespace CunninghamChain.JonesEvenTrace
open Finset Polynomial
noncomputable section
variable {I R T : Type*} [Fintype I] [CommRing R] [CommRing T]

def coordinates (a : I → R) : MvPolynomial I ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) a

omit [Fintype I] in
theorem map_coordinates (φ : R →+* T) (a : I → R) (u : MvPolynomial I ℤ) :
    φ (coordinates a u)=coordinates (fun i => φ (a i)) u := by
  unfold coordinates
  rw [MvPolynomial.map_eval₂Hom]
  congr 2
  exact Subsingleton.elim _ _

def coefficientPoint (n : ℕ) (f : R[X]) (i : Fin n) : R :=
  (-1:R)^(i.val+1)*f.coeff (n-(i.val+1))

def rootPolynomial (a : I → R) : R[X] := ∏ i, (X-C (a i))

theorem elementary_value (a : I → R) (i : Fin (Fintype.card I)) :
    coordinates a (MvPolynomial.esymm I ℤ (i.val+1))=
    coefficientPoint (Fintype.card I) (rootPolynomial a) i := by
  classical
  let s := univ.val.map a
  have card : s.card=Fintype.card I := by simp [s]
  have eq : (s.map (fun x => X-C x)).prod=rootPolynomial a := by
    simp only [s,rootPolynomial,Finset.prod,Multiset.map_map,Function.comp_def]
  have v:=s.prod_X_sub_C_coeff (k:=Fintype.card I-(i.val+1)) (by omega)
  rw [eq,card,show Fintype.card I-(Fintype.card I-(i.val+1))=i.val+1 by omega] at v
  have unit : (-1:R)^(i.val+1)*(-1)^(i.val+1)=1 := by rw [←mul_pow];simp
  rw [coefficientPoint,v,←mul_assoc,unit,one_mul]
  rw [show s=univ.val.map a from rfl,Finset.esymm_map_val]
  simp [coordinates,MvPolynomial.esymm]

def express (u : MvPolynomial I ℤ) (symm : u.IsSymmetric) :
    MvPolynomial (Fin (Fintype.card I)) ℤ :=
  (MvPolynomial.esymmAlgEquiv I ℤ rfl).symm ⟨u,symm⟩

theorem express_eq (u : MvPolynomial I ℤ) (symm : u.IsSymmetric) :
    MvPolynomial.aeval (fun i : Fin (Fintype.card I) => MvPolynomial.esymm I ℤ (i.val+1))
      (express u symm)=u := by
  rw [←MvPolynomial.esymmAlgHom_apply]
  exact congrArg Subtype.val ((MvPolynomial.esymmAlgEquiv I ℤ rfl).apply_symm_apply _)

def descend (u : MvPolynomial I ℤ) (symm : u.IsSymmetric) (f : R[X]) : R :=
  coordinates (coefficientPoint (Fintype.card I) f) (express u symm)

theorem descend_map (u : MvPolynomial I ℤ) (symm : u.IsSymmetric) (f : R[X]) (φ : R →+* T) :
    φ (descend u symm f)=descend u symm (f.map φ) := by
  simp only [descend,map_coordinates]
  congr 2
  funext i
  simp [coefficientPoint]

theorem descend_roots (u : MvPolynomial I ℤ) (symm : u.IsSymmetric) (a : I → R) :
    descend u symm (rootPolynomial a)=coordinates a u := by
  let e : MvPolynomial (Fin (Fintype.card I)) ℤ →+* MvPolynomial I ℤ := (MvPolynomial.aeval (fun i : Fin (Fintype.card I) =>
    MvPolynomial.esymm I ℤ (i.val+1))).toRingHom
  have eq : (coordinates a).comp e=coordinates (coefficientPoint (Fintype.card I) (rootPolynomial a)) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [e,coordinates]
    · intro i
      change coordinates a (MvPolynomial.aeval (R:=ℤ) _ (MvPolynomial.X i))=_
      simpa only [MvPolynomial.aeval_X,coordinates,MvPolynomial.eval₂Hom_X'] using elementary_value a i
  calc
    _ = ((coordinates a).comp e) (express u symm) := (RingHom.congr_fun eq _).symm
    _ = coordinates a u := congrArg (coordinates a) (express_eq u symm)

#print axioms descend_roots
end
end CunninghamChain.JonesEvenTrace
