import CunninghamJonesQuarticSquareClass
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! The cubic resolvent of the Jones quartic has a rational root at just three integral shifts. -/
namespace CunninghamChain.QuarticGalois
open Polynomial
noncomputable section

def quartic {R : Type*} [CommRing R] (m : R) : R[X] := X^4+X^3+X^2+X+C m
def resolvent {R : Type*} [CommRing R] (m : R) : R[X] := X^3-X^2+C (1-4*m)*X+C (3*m-1)

theorem quartic_shape {R : Type*} [Field R] (m : R) : (quartic m).Monic ∧ (quartic m).natDegree=4 := by
  unfold quartic
  constructor
  · monicity!
  · compute_degree!

theorem resolvent_shape {R : Type*} [CommRing R] [IsDomain R] (m : R) :
    (resolvent m).Monic ∧ (resolvent m).natDegree=3 := by
  unfold resolvent
  constructor
  · monicity!
  · compute_degree!

theorem map_quartic {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : R) :
    (quartic m).map f=quartic (f m) := by simp [quartic]
theorem map_resolvent {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : R) :
    (resolvent m).map f=resolvent (f m) := by simp [resolvent,_root_.map_ofNat]

theorem resolvent_irreducible {m : ℤ} (z : m≠0) (o : m≠1) (t : m≠12) :
    Irreducible (resolvent (m:ℚ)) := by
  have ⟨hm,hd⟩ := resolvent_shape m
  rw [←show (resolvent m).map (Int.castRingHom ℚ)=resolvent (m:ℚ) from map_resolvent _ _]
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro y mem
  have root := (mem_roots hm.ne_zero).mp mem
  rw [IsRoot.def] at root
  simp only [resolvent,eval_add,eval_sub,eval_pow,eval_X,eval_mul,eval_C] at root
  rcases resolvent_integer_root (show y^3-y^2+(1-4*m)*y+3*m-1=0 by linarith only [root]) with h|h|h
  · exact z h.1
  · exact o h.1
  · exact t h.1

#print axioms quartic_shape
#print axioms resolvent_shape
#print axioms resolvent_irreducible
end
end CunninghamChain.QuarticGalois
