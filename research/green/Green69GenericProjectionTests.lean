import Green69GridAffineCapacity
import Green69CubicEvaluationFrame

/-! Finitely many determinant and point-separation tests can be imposed on one planar projection. -/
namespace Green69GenericProjectionTests
open MvPolynomial Module Finset Green69GridAffineCapacity Green69CubicEvaluationFrame

abbrev PlanePoly := MvPolynomial (Fin 2) ℝ
abbrev Param (r : ℕ) := Fin 2 × Option (Fin r)
abbrev Poly (r : ℕ) := MvPolynomial (Param r) ℝ

noncomputable def project {r : ℕ} (a : Param r → ℝ) : Space r →ₗ[ℝ] Point :=
  (Pi.basisFun ℝ _).constr ℝ (fun j c => a (c,j))

theorem realize {r : ℕ} (g : Space r →ₗ[ℝ] Point) : ∃ a, project a=g := by
  refine ⟨fun (c,j) => g (Pi.basisFun ℝ _ j) c,(Pi.basisFun ℝ _).ext ?_⟩
  intro j
  simp [project]

theorem interpolate {r : ℕ} {I : Type*} (v : I → Space r) (indep : LinearIndependent ℝ v)
    (w : I → Point) : ∃ g : Space r →ₗ[ℝ] Point, ∀ i, g (v i)=w i := by
  let b := Basis.span indep
  obtain ⟨g,h⟩ := ((b.constr ℝ) w).exists_extend
  refine ⟨g,fun i => ?_⟩
  have at_i := LinearMap.congr_fun h (b i)
  change g (b i) = (b.constr ℝ w) (b i) at at_i
  rw [Basis.constr_basis] at at_i
  simpa [b] using at_i

noncomputable def entry {r : ℕ} (v : Space r) (c : Fin 2) : Poly r :=
  ∑ j, C (v j) * X (c,j)

theorem eval_entry {r : ℕ} (a : Param r → ℝ) (v : Space r) (c : Fin 2) :
    eval a (entry v c)=project a v c := by
  simp [entry,project,Basis.constr_apply_fintype,Finset.sum_apply,Pi.smul_apply]

noncomputable def testMatrix {r : ℕ} (d : ℕ) (v : Fin (Count d) → Space r) :
    Matrix (Fin (Count d)) (Fin (Count d)) (Poly r) :=
  fun i j => eval₂ C (entry (v i)) (basis d j : PlanePoly)

noncomputable def test {r : ℕ} (d : ℕ) (v : Fin (Count d) → Space r) : Poly r :=
  (testMatrix d v).det

theorem eval_test {r : ℕ} (a : Param r → ℝ) (d : ℕ) (v : Fin (Count d) → Space r) :
    eval a (test d v)=(sampleMatrix d (fun i => project a (v i))).det := by
  apply ((eval a).map_det (testMatrix d v)).trans
  apply congrArg Matrix.det
  ext i j
  change eval a (eval₂ C (entry (v i)) (basis d j : PlanePoly))=_
  rw [eval_eval₂]
  have id : (eval a).comp C = RingHom.id ℝ := by ext t;simp
  simp only [id,eval₂_id,eval_entry]
  rfl

theorem test_nonzero {r d : ℕ} (v : Fin (Count d) → Space r) (indep : LinearIndependent ℝ v) :
    test d v ≠ 0 := by
  obtain ⟨w,good⟩ := exists_frame d
  obtain ⟨g,hw⟩ := interpolate v indep w
  obtain ⟨a,rfl⟩ := realize g
  intro zero
  have eqn := eval_test a d v
  rw [zero,map_zero] at eqn
  apply good
  simpa only [hw] using eqn.symm

theorem entry_nonzero {m r : ℕ} {x y : Grid m r} (ne : x ≠ y) :
    entry (lift x-lift y) 0 ≠ 0 := by
  obtain ⟨i,diff⟩ : ∃ i, x i ≠ y i := by simpa [funext_iff] using ne
  let a : Param r → ℝ := fun z => if z=(0,some i) then 1 else 0
  intro zero
  have eqn := congrArg (eval a) zero
  simp [entry,a] at eqn
  apply diff
  apply Fin.ext
  exact_mod_cast (show ((x i:ℕ):ℝ)=(y i:ℕ) from by simpa [lift,sub_eq_zero] using eqn)

theorem avoid {r : ℕ} (S : Finset (Poly r)) (nz : 0 ∉ S) :
    ∃ a : Param r → ℝ, ∀ Q ∈ S, eval a Q ≠ 0 := by
  classical
  have prodnz : ∏ Q ∈ S, Q ≠ 0 := prod_ne_zero_iff.mpr fun Q hQ e => nz (e ▸ hQ)
  by_contra! h
  apply prodnz
  apply MvPolynomial.funext
  intro a
  obtain ⟨Q,hQ,z⟩ := h a
  rw [map_zero,map_prod]
  exact prod_eq_zero hQ z

theorem choose_projection (m r : ℕ) (D : Finset ℕ) :
    ∃ g : Space r →ₗ[ℝ] Point, Function.Injective (fun x : Grid m r => g (lift x)) ∧
      ∀ d ∈ D, ∀ v : Fin (Count d) → Grid m r, LinearIndependent ℝ (lift ∘ v) →
        (sampleMatrix d (fun i => g (lift (v i)))).det ≠ 0 := by
  classical
  let pairs := (univ : Finset (Grid m r × Grid m r)).image fun (x,y) => entry (lift x-lift y) 0
  let frames := D.biUnion fun d =>
    (univ : Finset (Fin (Count d) → Grid m r)).image (fun v => test d (lift ∘ v))
  obtain ⟨a,good⟩ := avoid ((pairs ∪ frames).erase 0) (notMem_erase _ _)
  refine ⟨project a,?_,?_⟩
  · intro x y eqn
    by_contra ne
    have h := good (entry (lift x-lift y) 0) (mem_erase.mpr ⟨entry_nonzero ne,
      mem_union_left _ (mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩)⟩)
    apply h
    change project a (lift x)=project a (lift y) at eqn
    rw [eval_entry,map_sub,eqn,sub_self]
    rfl
  · intro d hd v hi
    have h := good (test d (lift ∘ v)) (mem_erase.mpr ⟨test_nonzero _ hi,
      mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_image.mpr ⟨v,mem_univ _,rfl⟩⟩)⟩)
    simpa only [eval_test,Function.comp_apply] using h

#print axioms Green69GenericProjectionTests.PlanePoly
#print axioms Green69GenericProjectionTests.Param
#print axioms Green69GenericProjectionTests.Poly
#print axioms Green69GenericProjectionTests.project
#print axioms Green69GenericProjectionTests.realize
#print axioms Green69GenericProjectionTests.interpolate
#print axioms Green69GenericProjectionTests.entry
#print axioms Green69GenericProjectionTests.eval_entry
#print axioms Green69GenericProjectionTests.testMatrix
#print axioms Green69GenericProjectionTests.test
#print axioms Green69GenericProjectionTests.eval_test
#print axioms Green69GenericProjectionTests.test_nonzero
#print axioms Green69GenericProjectionTests.entry_nonzero
#print axioms Green69GenericProjectionTests.avoid
#print axioms Green69GenericProjectionTests.choose_projection
end Green69GenericProjectionTests
