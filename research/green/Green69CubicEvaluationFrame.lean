import Green69PlaneDegreeDimension

/-! Bounded-degree plane evaluation admits a nonsingular square test on real points. -/
namespace Green69CubicEvaluationFrame
open MvPolynomial Module Green69PlaneDegreeDimension
abbrev Point := Fin 2 → ℝ
noncomputable abbrev Count (d : ℕ) := finrank ℝ (Plane d)
noncomputable abbrev basis (d : ℕ) := Module.finBasis ℝ (Plane d)

noncomputable def value (d : ℕ) (x : Point) : Dual ℝ (Plane d) :=
  (aeval x).toLinearMap.comp (Plane d).subtype

theorem values_span (d : ℕ) : Submodule.span ℝ (Set.range (value d))=⊤ := by
  classical
  apply top_unique
  intro L _
  by_contra miss
  obtain ⟨f,nonzero,vanish⟩ := Submodule.exists_le_ker_of_notMem miss
  obtain ⟨F,rfl⟩ := (Module.evalEquiv ℝ (Plane d)).surjective f
  have zero : F=0 := by
    apply Subtype.ext
    apply MvPolynomial.funext
    intro x
    have h := LinearMap.mem_ker.mp (vanish (Submodule.subset_span (Set.mem_range_self x)))
    change eval x (F : MvPolynomial (Fin 2) ℝ)=0 at h
    simpa using h
  subst F
  simp at nonzero

noncomputable def sampleMatrix (d : ℕ) (x : Fin (Count d) → Point) :
    Matrix (Fin (Count d)) (Fin (Count d)) ℝ := fun i j => value d (x i) (basis d j)

theorem exists_frame (d : ℕ) : ∃ x : Fin (Count d) → Point, (sampleMatrix d x).det ≠ 0 := by
  classical
  obtain ⟨f,inside,_,indep⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range (value d))
  have dim : finrank ℝ (Submodule.span ℝ (Set.range (value d)))=Count d := by
    rw [values_span];simp [Count,Subspace.dual_finrank_eq]
  let idx := (finCongr dim).symm
  choose x hx using inside
  let readout : Dual ℝ (Plane d) →ₗ[ℝ] (Fin (Count d) → ℝ) :=
    LinearMap.pi fun j => Module.Dual.eval ℝ (Plane d) (basis d j)
  have inj : Function.Injective readout := by
    intro L L' h
    exact (basis d).ext (fun j => congrFun h j)
  refine ⟨fun j => x (idx j),isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp ?_))⟩
  have good := (indep.comp idx idx.injective).map' readout (LinearMap.ker_eq_bot.mpr inj)
  have same : (sampleMatrix d (fun j => x (idx j))).row=readout ∘ f ∘ idx := by
    funext i j
    change value d (x (idx i)) (basis d j)=f (idx i) (basis d j)
    rw [hx]
  rw [same]
  exact good

theorem detects {d : ℕ} {x : Fin (Count d) → Point} (regular : (sampleMatrix d x).det ≠ 0)
    (F : MvPolynomial (Fin 2) ℝ) (deg : F.totalDegree ≤ d) (zero : ∀ i, eval (x i) F=0) :
    F=0 := by
  classical
  let P : Plane d := ⟨F,(mem_restrictTotalDegree _ _ _).mpr deg⟩
  let v := fun j => (basis d).repr P j
  have hv : (sampleMatrix d x).mulVec v=0 := by
    funext i
    have h := congrArg (value d (x i)) ((basis d).sum_repr P)
    simp only [map_sum,map_smul,smul_eq_mul] at h
    change (∑ j, value d (x i) (basis d j) * v j)=0
    simpa [v,mul_comm,show value d (x i) P=0 from zero i] using h
  have allzero := Matrix.eq_zero_of_mulVec_eq_zero regular hv
  have Pzero : P=0 := by
    apply (basis d).repr.injective
    ext j
    simpa [v] using congrFun allzero j
  exact congrArg Subtype.val Pzero

#print axioms Green69CubicEvaluationFrame.Point
#print axioms Green69CubicEvaluationFrame.Count
#print axioms Green69CubicEvaluationFrame.basis
#print axioms Green69CubicEvaluationFrame.value
#print axioms Green69CubicEvaluationFrame.values_span
#print axioms Green69CubicEvaluationFrame.sampleMatrix
#print axioms Green69CubicEvaluationFrame.exists_frame
#print axioms Green69CubicEvaluationFrame.detects
end Green69CubicEvaluationFrame
