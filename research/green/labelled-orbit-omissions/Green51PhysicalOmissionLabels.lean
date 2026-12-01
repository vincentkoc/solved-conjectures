import Green51SparseOrbitLabelLaw

/-! # Exact labelled fibres of the nonvertical omitted graph sums -/

open scoped Pointwise

open Finset Green51FibreBalance Green51FrobeniusCubicOrbit Green51CubicRelationRanks
open Green51TwistedGraphs Green51QuarticGraphs Green51RandomCubicWindow Green51PunctureUnions
open scoped Classical Pointwise

namespace Green51LabelledOmissions

variable {K I : Type*} [Field K] [Fintype K] [Fintype I] [CharP K 2] [Algebra F K]

theorem shifted_point_test (u b z : I → K) (nu : ∀ i,u i≠0) (e : ℕ) {h : K} (nh : h≠0)
    (t : K) (i : I) :
    (h,t*h^3)∉graph (polynomial (u i) (b i) (z i) (e+2))+graph (polynomial (u i) (b i) (z i) (e+2))
      ↔ Algebra.trace F K ((b i/u i)*h^(degree e)+t/u i) = -(Algebra.trace F K 1+1) := by
  classical
  let f := fun i => polynomial (u i) (b i) (z i) (e+2)
  have word : membershipWord f (h,t*h^3)=hitWord u z (shears b (e+2)) h (t*h^3) := by
    simpa only [f,polynomial_eq] using word_eq u z (shears b (e+2)) h (t*h^3)
  rw [hit_word_eq u z _ nu nh,flag_as_signal u _ nh,signal_eq] at word
  have at_i := congrFun word i
  rw [Pi.add_apply,joint_trace] at at_i
  change membershipWord f (h,t*h^3) i=Algebra.trace F K ((b i/u i)*h^(degree e)+t/u i)+
    (Algebra.trace F K 1+1) at at_i
  have test : (h,t*h^3)∉graph (f i)+graph (f i) ↔ membershipWord f (h,t*h^3) i=0 := by
    by_cases ins : (h,t*h^3)∈graph (f i)+graph (f i) <;> simp [membershipWord,ins]
  change (h,t*h^3)∉graph (f i)+graph (f i) ↔ _
  rw [test,at_i,add_eq_zero_iff_eq_neg]

theorem physical_point_test {m : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (u b z : I → K) (nu : ∀ i,u i≠0) (e : ℕ) {h : K} (nh : h≠0) (y : K) (i : I) :
    (h,y)∉graph (polynomial (u i) (b i) (z i) e)+graph (polynomial (u i) (b i) (z i) e) ↔
      Algebra.trace F K ((b i/u i)*h^(2^(e+m)-3)+(y/h^3)/u i) = -(Algebra.trace F K 1+1) := by
  have shift : e+m-2+2=e+m := by omega
  have cancel : y/h^3*h^3=y := div_mul_cancel₀ y (pow_ne_zero 3 nh)
  have test := shifted_point_test u b z nu (e+m-2) nh (y/h^3) i
  rw [cancel] at test
  simpa only [shift,periodic m e dim,degree] using test

noncomputable def uncovered (z : I → K) (e : ℕ) (v : I → Kˣ×K) : Finset (K×K) :=
  univ.filter (fun p => p.1≠0 ∧ ∀ i,
    p∉graph (polynomial ((v i).1:K) (v i).2 (z i) e)+graph (polynomial ((v i).1:K) (v i).2 (z i) e))

noncomputable def liftCells (K : Type*) [Field K] [Fintype K] (j : ℕ) (S : Finset (K×K)) : Finset (K×K) :=
  univ.filter (fun p => p.1≠0 ∧ (p.1^j,p.2/p.1^3)∈S)

theorem uncovered_eq_lift {m n : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (z : Fin n → K) (e : ℕ) (v : Fin n → Kˣ×K) :
    uncovered z e v = liftCells K (2^(e+m)-3)
      (rowLabels (cells K (2^(e+m)-3)) (-(Algebra.trace F K 1+1)) v) := by
  classical
  ext ⟨h,y⟩
  simp only [uncovered,liftCells,mem_filter,mem_univ,true_and,row_label_test]
  apply and_congr_right
  intro nh
  have cell : (h^(2^(e+m)-3),y/h^3)∈cells K (2^(e+m)-3) :=
    mem_product.mpr ⟨mem_image.mpr ⟨Units.mk0 h nh,mem_univ _,rfl⟩,mem_univ _⟩
  rw [and_iff_right cell]
  apply forall_congr'
  intro i
  exact physical_point_test hm dim (fun a => ((v a).1:K)) (fun a => (v a).2) z
    (fun a => (v a).1.ne_zero) e nh y i

end Green51LabelledOmissions

#print axioms Green51LabelledOmissions.shifted_point_test
#print axioms Green51LabelledOmissions.physical_point_test
#print axioms Green51LabelledOmissions.uncovered
#print axioms Green51LabelledOmissions.liftCells
#print axioms Green51LabelledOmissions.uncovered_eq_lift
