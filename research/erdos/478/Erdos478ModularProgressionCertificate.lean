import Erdos478CoefficientBoxHeight
import Erdos478SeparatedAffineDegrees
import Erdos478LocalCollisionResultant

/-! Integer polynomials in two coefficients certify a short affine dependence
among collision endpoints, uniformly over every modular stride. -/
namespace Erdos478.ProgressionErasures
open Polynomial Finset LocalSpacing
noncomputable section

def symbolic (f g h : ℤ[X]) (d e k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  relation (f.map MvPolynomial.C) (g.map MvPolynomial.C) (h.map MvPolynomial.C)
    d e k (MvPolynomial.X 0) (MvPolynomial.X 1)

theorem specialize (f g h : ℤ[X]) (hg : g.Monic) (d e k : ℕ) (a b : ℤ) :
    MvPolynomial.eval ![a,b] (symbolic f g h d e k)=relation f g h d e k a b := by
  let φ := MvPolynomial.eval ![a,b]
  have lift (P : ℤ[X]) : (P.map MvPolynomial.C).map φ=P := by
    rw [Polynomial.map_map,RingHom.ext_int (φ.comp _) (RingHom.id ℤ),Polynomial.map_id]
  unfold symbolic
  change φ _=_
  rw [relation_map _ _ _ _ (hg.map _),lift,lift,lift]
  simp [φ]

structure EndpointType where
  shift : ℕ
  length : ℕ
  positive : 0<length
deriving DecidableEq

def EndpointType.poly (s : EndpointType) (R : Type*) [CommRing R] :=
  translatedGap R s.shift s.length

theorem EndpointType.degree (s : EndpointType) (R : Type*) [CommRing R] [IsDomain R] :
    (s.poly R).IsMonicOfDegree s.length := translated_degree R _ s.positive

def certificate (s u v : EndpointType) :=
  symbolic (s.poly ℤ) (u.poly ℤ) (v.poly ℤ) s.length u.length v.length

private theorem mapped_certificate (s u v : EndpointType) (K : Type*) [Field K] (a b : ℤ) :
    ((MvPolynomial.eval ![a,b] (certificate s u v):ℤ):K)=
      relation (s.poly K) (u.poly K) (v.poly K) s.length u.length v.length (a:K) (b:K) := by
  rw [certificate,specialize _ _ _ (u.degree ℤ).monic]
  change Int.castRingHom K _=_
  rw [relation_map _ _ _ _ (u.degree ℤ).monic]
  simp only [EndpointType.poly,map_translated,Int.coe_castRingHom]

theorem certificate_nonzero (s u v : EndpointType) (gap : u.length*s.length<v.length)
    (a b : ℤ) (nz : a+b≠0) : MvPolynomial.eval ![a,b] (certificate s u v)≠0 := by
  intro zero
  have rel := mapped_certificate s u v ℚ a b
  rw [zero,Int.cast_zero] at rel
  exact relation_ne _ _ _ (s.degree ℚ) (u.degree ℚ) (v.degree ℚ).natDegree_eq
    (translated_irreducible _ s.positive).separable (translated_irreducible _ u.positive).separable
    (translated_irreducible _ v.positive) gap _ _ (by exact_mod_cast nz) rel.symm

theorem certificate_divides (s u v : EndpointType) (p : ℕ) [Fact p.Prime] (a b : ℤ)
    {x y z : ZMod p} (rx : (s.poly (ZMod p)).IsRoot x) (ry : (u.poly (ZMod p)).IsRoot y)
    (rz : (v.poly (ZMod p)).IsRoot z) (linear : a*x+b*y=((a:ZMod p)+b)*z) :
    p∣(MvPolynomial.eval ![a,b] (certificate s u v)).natAbs := by
  let P := pairPoly (s.poly ℤ) (u.poly ℤ) s.length u.length a b
  have lift (K : Type) [Field K] : P.map (Int.castRingHom K)=
      pairPoly (s.poly K) (u.poly K) s.length u.length (a:K) (b:K) := by
    rw [show P=pairPoly _ _ _ _ a b from rfl,pair_map _ _ _ (u.degree ℤ).monic]
    simp only [EndpointType.poly,map_translated,Int.coe_castRingHom]
  have size : P.natDegree=u.length*s.length := by
    rw [←natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) (by exact Int.cast_injective),lift ℚ]
    exact (pair_degree _ _ (s.degree ℚ) (u.degree ℚ) (translated_irreducible _ s.positive).separable
      (translated_irreducible _ u.positive).separable _ _).natDegree_eq
  have bound := (natDegree_map_le (p:=P) (f:=Int.castRingHom (ZMod p))).trans size.le
  rw [lift (ZMod p)] at bound
  have hit := relation_of_roots _ _ _ (s.degree _).natDegree_eq.le (u.degree _).natDegree_eq.le
    (v.degree _).natDegree_eq.le s.positive v.positive (a:ZMod p) (b:ZMod p) bound rx ry rz linear
  have zero := (mapped_certificate s u v (ZMod p) a b).trans hit
  exact Int.ofNat_dvd_left.mp ((CharP.intCast_eq_zero_iff _ p _).mp zero)

#print axioms specialize
#print axioms certificate_nonzero
#print axioms certificate_divides
end
end Erdos478.ProgressionErasures
