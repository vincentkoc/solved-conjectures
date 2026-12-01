import CunninghamJonesQuinticFieldDegree
import CunninghamJonesLongFrobeniusOrbit
import CunninghamJonesRationalRootLifts

/-! The binary cyclotomic orbit forces each reducible Jones quintic to have a rational root. -/
namespace CunninghamChain.QuinticRunge
open Polynomial JonesAuxiliary JonesRootLifts
private theorem binary_order : orderOf (2 : ZMod 5)=4 := by
  apply (orderOf_eq_iff (by decide)).mpr
  refine ⟨by decide,?_⟩
  intro m hm hp
  interval_cases m <;> decide

theorem quintic_degree (t : ℕ) : (quintic t).natDegree=5 := by
  rw [quintic,natDegree_map_eq_of_injective Int.cast_injective,(jonesSumPolynomial_shape ..).1]

theorem quintic_irreducible_iff (t : ℕ) : Irreducible (quintic t) ↔ ¬hasRoot t 5 := by
  constructor
  · rintro irr ⟨x,hx⟩
    have d := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root irr hx)
    rw [quintic_degree] at d
    contradiction
  intro none
  let f := jonesSumPolynomial (jonesConstant t) 5
  have fm : f.Monic := (jonesSumPolynomial_shape ..).2 (by decide)
  have fd : f.natDegree=5 := (jonesSumPolynomial_shape ..).1
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast fm.isPrimitive).mp
  apply fm.irreducible_iff_natDegree.mpr
  refine ⟨fun eq => by rw [eq,natDegree_one] at fd;omega,?_⟩
  intro A B ha hb prod
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have bound := small_factor_of_order (p:=2) (m:=jonesConstant t) (j:=5)
    (dvd_mul_right ..) (by decide) (by decide) ha hb prod
  simp only [Nat.cast_ofNat,binary_order] at bound
  have lin (D : ℤ[X]) (mon : D.Monic) (dv : D∣f) (small : D.natDegree≤1) : D.natDegree=0 := by
    by_contra nz
    have linear := mon.eq_X_add_C (show D.natDegree=1 by omega)
    have r : D.IsRoot (-(D.coeff 0)) := by
      change D.eval _=0
      conv_lhs => arg 2;rw [linear]
      simp
    exact none ⟨_,(r.dvd dv).map (f:=Int.castRingHom ℚ)⟩
  rcases le_total A.natDegree B.natDegree with l|l
  · exact Or.inl (lin A ha (prod ▸ dvd_mul_right ..) (by omega))
  · exact Or.inr (lin B hb (prod ▸ dvd_mul_left ..) (by omega))

#print axioms quintic_degree
#print axioms quintic_irreducible_iff
end CunninghamChain.QuinticRunge
