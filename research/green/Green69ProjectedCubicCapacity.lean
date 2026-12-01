import FormalConjectures.GreensOpenProblems.«69»
import Green69GenericProjectionTests

/-! The generic planar image retains the line cap and has uniformly bounded cubic sections. -/
namespace Green69ProjectedCubicCapacity
open Green69GridAffineCapacity Green69PlaneDegreeDimension Green69CubicEvaluationFrame
open Green69GenericProjectionTests Finset MvPolynomial Module

def pairPoint (v : Point) : ℝ × ℝ := (v 0,v 1)

theorem vector_pair (v : Point) : ![(pairPoint v).1,(pairPoint v).2]=v := by
  funext i;fin_cases i <;> rfl

theorem pairPoint_injective : Function.Injective pairPoint := by
  intro u v h
  rw [← vector_pair u,← vector_pair v,h]

noncomputable def imageGrid {m r : ℕ} (g : Space r →ₗ[ℝ] Point) : Finset (ℝ × ℝ) :=
  univ.image (fun x : Grid m r => pairPoint (g (lift x)))

theorem image_size {m r : ℕ} {g : Space r →ₗ[ℝ] Point}
    (inj : Function.Injective (fun x : Grid m r => g (lift x))) :
    (imageGrid (m:=m) g).card=m^r := by
  unfold imageGrid
  rw [card_image_of_injective _ (show Function.Injective (fun x : Grid m r => pairPoint (g (lift x))) from pairPoint_injective.comp inj)]
  simp [Grid]

theorem rank_of_vanishing {m r d t : ℕ} (g : Space r →ₗ[ℝ] Point) (dim : Count d=t+2)
    (good : ∀ v : Fin (Count d) → Grid m r, LinearIndependent ℝ (lift ∘ v) →
      (sampleMatrix d (fun i => g (lift (v i)))).det ≠ 0)
    (T : Finset (Grid m r)) (F : PlanePoly) (nz : F ≠ 0) (deg : F.totalDegree ≤ d)
    (zero : ∀ x∈T, eval (g (lift x)) F=0) :
    finrank ℝ (Submodule.span ℝ (lift '' (T : Set (Grid m r)))) ≤ t+1 := by
  classical
  let U := lift '' (T : Set (Grid m r))
  let W := Submodule.span ℝ U
  change finrank ℝ W ≤ t+1
  by_contra! too
  obtain ⟨f,inside,_,indep⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ U
  choose v hT hv using inside
  let e : Fin (Count d) ↪ Fin (finrank ℝ W) := Fin.castLEEmb (by omega)
  have hdr : LinearIndependent ℝ (lift ∘ (v ∘ e)) := by
    have eqn : lift ∘ (v ∘ e)=f ∘ e := funext fun i => hv (e i)
    rw [eqn]
    exact indep.comp e e.injective
  exact nz (detects (good _ hdr) F deg (fun i => zero _ (hT (e i))))

theorem sparse {m r d t : ℕ} (hm : 0 < m) (g : Space r →ₗ[ℝ] Point) (dim : Count d=t+2)
    (good : ∀ v : Fin (Count d) → Grid m r, LinearIndependent ℝ (lift ∘ v) →
      (sampleMatrix d (fun i => g (lift (v i)))).det ≠ 0)
    {S : Finset (ℝ × ℝ)} (sub : S ⊆ imageGrid (m:=m) g)
    (F : PlanePoly) (nz : F ≠ 0) (deg : F.totalDegree ≤ d)
    (zero : ∀ a∈S, eval ![a.1,a.2] F=0) : S.card ≤ m^t := by
  classical
  let T := (univ : Finset (Grid m r)).filter fun x => pairPoint (g (lift x))∈S
  let U := lift '' (T : Set (Grid m r))
  let W := Submodule.span ℝ U
  have rank := rank_of_vanishing g dim good T F nz deg (fun x hx => by
    simpa only [vector_pair] using zero _ (mem_filter.mp hx).2)
  have cap := homogeneous_bound hm W rank T (fun x hx => Submodule.subset_span ⟨x,hx,rfl⟩)
  have cover : S ⊆ T.image fun x => pairPoint (g (lift x)) := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp (sub ha)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  exact (card_le_card cover).trans (card_image_le.trans cap)

theorem line_equation {S : Finset (ℝ × ℝ)} (line : Collinear ℝ (S : Set (ℝ × ℝ))) :
    ∃ F : PlanePoly, F ≠ 0 ∧ F.totalDegree ≤ 1 ∧ ∀ a ∈ S, eval ![a.1,a.2] F=0 := by
  obtain ⟨o,v,h⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k:=ℝ) _).mp line
  by_cases vx : v.1=0
  · refine ⟨X 0-C o.1,?_,(totalDegree_sub _ _).trans (by simp),?_⟩
    · intro eqn
      have bad := congrArg (eval ![o.1+1,(0:ℝ)]) eqn
      simp at bad
    · intro a ha
      obtain ⟨t,rfl⟩ := h a ha
      simp [vx]
  · let b := v.2/v.1
    have bv : b*v.1=v.2 := div_mul_cancel₀ _ vx
    let w := o.2-b*o.1
    refine ⟨X 1-C b*X 0-C w,?_,?_,?_⟩
    · intro eqn
      have bad := congrArg (eval ![(0:ℝ),w+1]) eqn
      simp at bad
    · apply (totalDegree_sub _ _).trans (max_le ?_ (by simp))
      apply (totalDegree_sub _ _).trans (max_le (by simp) ?_)
      apply (totalDegree_mul _ _).trans
      simp
    · intro a ha
      obtain ⟨t,rfl⟩ := h a ha
      change eval ![t*v.1+o.1,t*v.2+o.2] _=0
      simp [w]
      linear_combination -t*bv

theorem caps (m r : ℕ) (hm : 0 < m) :
    ∃ g : Space r →ₗ[ℝ] Point, Function.Injective (fun x : Grid m r => g (lift x)) ∧
      Green69.AtMostOnLine m (imageGrid (m:=m) g) ∧
      ∀ S ⊆ imageGrid (m:=m) g, Green69.OnCubic S → S.card ≤ m^8 := by
  obtain ⟨g,inj,good⟩ := choose_projection m r {1,3}
  refine ⟨g,inj,?_,?_⟩
  · intro S sub line
    obtain ⟨F,nz,deg,zero⟩ := line_equation line
    simpa using sparse hm g (t:=1) degree_one (good 1 (by simp)) sub F nz deg zero
  · intro S sub cubic
    obtain ⟨F,nz,deg,zero⟩ := cubic
    exact sparse hm g (t:=8) degree_three (good 3 (by simp)) sub F nz deg zero

#print axioms Green69ProjectedCubicCapacity.pairPoint
#print axioms Green69ProjectedCubicCapacity.vector_pair
#print axioms Green69ProjectedCubicCapacity.pairPoint_injective
#print axioms Green69ProjectedCubicCapacity.imageGrid
#print axioms Green69ProjectedCubicCapacity.image_size
#print axioms Green69ProjectedCubicCapacity.rank_of_vanishing
#print axioms Green69ProjectedCubicCapacity.sparse
#print axioms Green69ProjectedCubicCapacity.line_equation
#print axioms Green69ProjectedCubicCapacity.caps
end Green69ProjectedCubicCapacity
