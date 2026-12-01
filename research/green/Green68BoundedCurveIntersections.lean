import Green68MonicGraphFactors
import Green68SeparatedSecantGraphs

/-! A curve of degree d meets a noncontained parabola segment in at most 2d points. -/
namespace Green68BoundedCurveIntersections
open MvPolynomial Finset Green68MonicGraphFactors Green68SeparatedSecantGraphs
open Green68ShearedParabolaChords Green68SlopeIntervalSeparation

theorem eval_restriction {K : Type*} [Field K] (u x : K) (F : Plane K) :
    (restrictTo u F).eval x = eval ![x,ordinate u x] F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [restrictTo]
  | add P Q hp hq => simp [hp,hq]
  | mul_X P i hp =>
    rw [map_mul,Polynomial.eval_mul,hp,map_mul]
    congr 1
    fin_cases i <;> simp [restrictTo,shearPoly,ordinate]

theorem restricted_degree {K : Type*} [Field K] (u : K) (F : Plane K) :
    (restrictTo u F).natDegree ≤ 2*F.totalDegree := by
  classical
  let g : Fin 2 → Polynomial K := ![Polynomial.X,shearPoly u]
  have gd (i : Fin 2) : (g i).natDegree ≤ 2 := by
    fin_cases i
    · simp [g]
    · change (Polynomial.X^2+Polynomial.C u*Polynomial.X).natDegree ≤ 2
      apply Polynomial.natDegree_add_le_of_degree_le
      · simp
      · apply Polynomial.natDegree_mul_le.trans
        simp
  conv_lhs => rw [F.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  change (eval₂ Polynomial.C g (monomial m (coeff m F))).natDegree ≤ _
  rw [eval₂_monomial]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C,zero_add]
  change (∏ i ∈ m.support,g i ^ m i).natDegree ≤ _
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc ∑ i ∈ m.support, (g i ^ m i).natDegree ≤ ∑ i ∈ m.support, 2*m i := by
         apply sum_le_sum
         intro i _
         exact (Polynomial.natDegree_pow_le).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (m i) (gd i))
       _ = 2*(m.sum fun _ e => e) := by rw [Finsupp.sum, mul_sum]
       _ ≤ 2*F.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hm)

noncomputable def hits {p : ℕ} [Fact p.Prime] (M i : ℕ) (F : Plane (ZMod p)) : Finset ℕ :=
  (Icc 1 M).filter fun x => eval (point p M i x) F=0

theorem hit_bound {p M i : ℕ} [Fact p.Prime] (mp : M < p) (F : Plane (ZMod p))
    (proper : restrictTo ((2*M*i:ℕ):ZMod p) F ≠ 0) :
    (hits M i F).card ≤ 2*F.totalDegree := by
  classical
  let f := restrictTo ((2*M*i:ℕ):ZMod p) F
  let T := (hits M i F).image (fun x : ℕ => (x:ZMod p))
  have roots : T.val ⊆ f.roots := by
    intro t ht
    change t ∈ (hits M i F).image (fun x : ℕ => (x:ZMod p)) at ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    apply (Polynomial.mem_roots proper).mpr
    exact (eval_restriction _ _ F).trans (mem_filter.mp hx).2
  have card : T.card=(hits M i F).card := by
    apply card_image_of_injOn
    intro x hx y hy eqn
    exact cast_injective mp (mem_Icc.mp (mem_filter.mp hx).1).2 (mem_Icc.mp (mem_filter.mp hy).1).2 eqn
  rw [← card]
  exact (Polynomial.card_le_degree_of_subset_roots roots).trans (restricted_degree _ _)

#print axioms Green68BoundedCurveIntersections.eval_restriction
#print axioms Green68BoundedCurveIntersections.restricted_degree
#print axioms Green68BoundedCurveIntersections.hits
#print axioms Green68BoundedCurveIntersections.hit_bound
end Green68BoundedCurveIntersections
