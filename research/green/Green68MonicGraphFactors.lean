import Mathlib

/-! Restriction to a parabola and the total degree cost of containing distinct shears. -/
namespace Green68MonicGraphFactors
open MvPolynomial Finset
variable {K : Type*} [Field K]
abbrev Plane (K : Type*) [Field K] := MvPolynomial (Fin 2) K

noncomputable def shearPoly (u : K) : Polynomial K := Polynomial.X^2+Polynomial.C u*Polynomial.X
noncomputable def restrictTo (u : K) : Plane K →+* Polynomial K :=
  eval₂Hom Polynomial.C ![Polynomial.X,shearPoly u]
noncomputable def embedAxis : Polynomial K →+* Plane K :=
  Polynomial.eval₂RingHom C (X 0)
noncomputable def equation (u : K) : Plane K := X 1-(X 0^2+C u*X 0)

theorem restriction_remainder (u : K) (F : Plane K) :
    equation u ∣ F-embedAxis (restrictTo u F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [restrictTo,embedAxis]
  | add P Q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X P i hp =>
    have hx : equation u ∣ X i-embedAxis (restrictTo u (X i)) := by
      fin_cases i
      · simp [restrictTo,embedAxis]
      · simp [restrictTo,embedAxis,shearPoly,equation]
    rw [map_mul,map_mul]
    have h := dvd_add (dvd_mul_of_dvd_left hp (X i)) (dvd_mul_of_dvd_right hx (embedAxis (restrictTo u P)))
    convert h using 1
    ring

theorem divides {u : K} {F : Plane K} (h : restrictTo u F=0) : equation u ∣ F := by
  simpa [h] using restriction_remainder u F

theorem equation_degree (u : K) : (equation u).totalDegree=2 := by
  have low : (X (1:Fin 2)-C u*X 0 : Plane K).totalDegree ≤ 1 := by
    apply (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · simp
    · apply (totalDegree_mul _ _).trans
      simp
  have form : equation u= -(X (0:Fin 2)^2)+(X 1-C u*X 0) := by
    dsimp [equation];ring
  rw [form,totalDegree_add_eq_left_of_totalDegree_lt, totalDegree_neg,totalDegree_X_pow]
  simpa only [totalDegree_neg,totalDegree_X_pow] using (lt_of_le_of_lt low (by decide : 1<2))

theorem other_factor {u v : K} (h : u ≠ v) : restrictTo v (equation u) ≠ 0 := by
  have id : restrictTo v (equation u) = Polynomial.C (v-u)*Polynomial.X := by
    simp [equation,restrictTo,shearPoly]; ring
  rw [id]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr h.symm)) Polynomial.X_ne_zero

theorem degree_cost (S : Finset K) (F : Plane K) (nz : F ≠ 0)
    (inside : ∀ u ∈ S, restrictTo u F=0) : 2*S.card ≤ F.totalDegree := by
  classical
  induction S using Finset.induction_on generalizing F with
  | empty => simp
  | @insert u S hu ih =>
    obtain ⟨G,eqn⟩ := divides (inside u (mem_insert_self u S))
    have gn : G ≠ 0 := by intro h;apply nz;simp [eqn,h]
    have nzE : equation u ≠ 0 := by intro h;have e := equation_degree u;rw [h] at e;simp at e
    have hG : ∀ v ∈ S, restrictTo v G=0 := by
      intro v hv
      have e := inside v (mem_insert_of_mem hv)
      rw [eqn,map_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (other_factor (by intro h;apply hu;simpa [h] using hv))
    rw [card_insert_of_notMem hu,eqn,totalDegree_mul_of_isDomain nzE gn,equation_degree]
    have := ih G gn hG
    omega

#print axioms Green68MonicGraphFactors.Plane
#print axioms Green68MonicGraphFactors.shearPoly
#print axioms Green68MonicGraphFactors.restrictTo
#print axioms Green68MonicGraphFactors.embedAxis
#print axioms Green68MonicGraphFactors.equation
#print axioms Green68MonicGraphFactors.restriction_remainder
#print axioms Green68MonicGraphFactors.divides
#print axioms Green68MonicGraphFactors.equation_degree
#print axioms Green68MonicGraphFactors.other_factor
#print axioms Green68MonicGraphFactors.degree_cost
end Green68MonicGraphFactors
