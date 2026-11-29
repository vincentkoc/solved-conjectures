import ThetaJointHardyMomentLaw

/-! Every rectangular test with countable one-dimensional boundaries is a joint continuity set. -/
noncomputable section
open Filter Set Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaJointHardyBoxes
open ThetaJointHardyMomentLaw ThetaFiniteHardyObservables ThetaProfiniteUnits ThetaCharacterPrimeMeans
open ThetaPrimeLaw ThetaNaturalPrimeMeans

def power {k : ℕ} (i : Fin k) (z : Space k) := z.1.2 i
def residue {k : ℕ} (z : Space k) := z.1.1
def constraints {k : ℕ} (I : Fin k → Set ℝ) (s : Finset (Fin k)) := {z : Space k | ∀ i∈s, power i z∈I i}
def box {k : ℕ} (r : ℕ) (I : Fin k → Set ℝ) (J : Set ℝ) : Set (Space k) :=
  (residue ⁻¹' {r}) ∩ (constraints I Finset.univ ∩ Prod.snd ⁻¹' J)

lemma cp {k : ℕ} (i : Fin k) : Continuous (power i) := (continuous_apply i).comp (continuous_snd.comp continuous_fst)
lemma cr {k : ℕ} : Continuous (@residue k) := continuous_fst.comp continuous_fst
lemma add_equation {k : ℕ} (I : Fin k → Set ℝ) (s : Finset (Fin k)) (i : Fin k) :
    constraints I (insert i s)=(power i ⁻¹' I i) ∩ constraints I s := by
  ext z; simp [constraints]

lemma open_constraints {k : ℕ} {I : Fin k → Set ℝ} (h : ∀ i, IsOpen (I i)) (s : Finset (Fin k)) :
    IsOpen (constraints I s) := by
  induction s using Finset.induction_on with
  | empty => simp [constraints]
  | insert i s _ ih => rw [add_equation];exact ((h i).preimage (cp i)).inter ih

lemma measurable_constraints {k : ℕ} {I : Fin k → Set ℝ} (h : ∀ i, MeasurableSet (I i)) (s : Finset (Fin k)) :
    MeasurableSet (constraints I s) := by
  induction s using Finset.induction_on with
  | empty => simp [constraints]
  | insert i s _ ih => rw [add_equation];exact ((cp i).measurable (h i)).inter ih

theorem measurable {k : ℕ} (r : ℕ) {I : Fin k → Set ℝ} {J : Set ℝ}
    (hI : ∀ i,MeasurableSet (I i)) (hJ : MeasurableSet J) : MeasurableSet (box r I J) :=
  (cr.measurable (measurableSet_singleton r)).inter ((measurable_constraints hI _).inter (measurable_snd hJ))

theorem isOpen_box {k : ℕ} (r : ℕ) {I : Fin k → Set ℝ} {J : Set ℝ}
    (hI : ∀ i,IsOpen (I i)) (hJ : IsOpen J) : IsOpen (box r I J) :=
  ((isOpen_discrete {r}).preimage cr).inter ((open_constraints hI _).inter (hJ.preimage continuous_snd))

lemma inter_null {T : Type*} [TopologicalSpace T] [MeasurableSpace T] (μ : Measure T)
    {A B : Set T} (a : μ (frontier A)=0) (b : μ (frontier B)=0) : μ (frontier (A∩B))=0 :=
  measure_mono_null ((frontier_inter_subset A B).trans (union_subset_union inter_subset_left inter_subset_right))
    (measure_union_null a b)

theorem boundary (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {k q : ℕ} {D : Fin k → ℝ} (hD : ∀ i,0<D i) (r : ℕ) {I : Fin k → Set ℝ} {J : Set ℝ}
    (hI : ∀ i,(frontier (I i)).Countable) (hJ : (frontier J).Countable) :
    (distribution q hD F : Measure (Space k)) (frontier (box r I J))=0 := by
  let μ : Measure (Space k) := distribution q hD F
  have e : IsClopen ((@residue k) ⁻¹' {r}) := (isClopen_discrete {r}).preimage cr
  have base : μ (frontier ((@residue k) ⁻¹' {r}))=0 := by rw [e.frontier_eq,measure_empty]
  have each (i : Fin k) : μ (frontier (power i ⁻¹' I i))=0 :=
    measure_mono_null ((cp i).frontier_preimage_subset _) (null_moment (q:=q) hD i F (hI i))
  have folded (s : Finset (Fin k)) : μ (frontier (constraints I s))=0 := by
    induction s using Finset.induction_on with
    | empty => simp [constraints]
    | insert i s _ ih => rw [add_equation];exact inter_null μ (each i) ih
  exact inter_null μ base (inter_null μ (folded _) (measure_mono_null
    (continuous_snd.frontier_preimage_subset _) (null_residual (q:=q) hAP hF hD hJ)))

#print axioms isOpen_box
#print axioms boundary
end Arxiv.«2501.03234».ThetaJointHardyBoxes
