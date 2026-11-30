import Green51MixedFlatTuples
import Green51RelabelledGraphCounts

/-! # Moving the positive and negative tuples through the same affine coordinates -/

open scoped Pointwise

namespace Green51HiddenQuotientExperiments
open Finset Green53BasisHoles Green51FixedCodimensionFlats Green51FlatMultiplicityLaw Green51AffineCountConcentration
open scoped Classical

theorem row_membership {V : Type*} [Fintype V] [DecidableEq V] {k h : ℕ} (s : Finset V) (a : Sample V k h) :
    a∈rows k h s ↔ (∀ j,a.1 j∉s) ∧ ∀ j,a.2 j∈s := by
  simp [rows,clean,Fintype.mem_piFinset]

noncomputable def splitSample (n r k h : ℕ) : Sample (Cube (n+r)) k h ≃ Sample (Cube n × Cube r) k h :=
  Equiv.prodCongr (splitTuple n r k) (splitTuple n r h)

theorem split_membership {n r k h : ℕ} (f : Hom n r) (a : Sample (Cube (n+r)) k h) :
    a∈rows k h (pulled f) ↔ splitSample n r k h a∈rows k h (graph f) := by
  rw [row_membership,row_membership]
  simp only [graph_points]
  rfl

noncomputable def motionSample (d k h : ℕ) (g : Motion d) : Sample (Cube d) k h ≃ Sample (Cube d) k h :=
  Equiv.prodCongr (tupleMotion k g) (tupleMotion h g)

noncomputable def incidence {d r k h : ℕ} (a : Sample (Cube d) k h) (s : Carrier d r) : ℝ :=
  if a∈rows k h s.val then 1 else 0

theorem move_incidence {d r k h : ℕ} (a : Sample (Cube d) k h) (g : Motion d) (s : Carrier d r) :
    incidence a (g • s)=incidence ((motionSample d k h g).symm a) s := by
  have e : a∈rows k h (g • s).val ↔ (motionSample d k h g).symm a∈rows k h s.val := by
    rw [carrier_smul,row_membership,row_membership]
    simp only [mem_moved]
    rfl
  by_cases z : a∈rows k h (g • s).val
  · unfold incidence;rw [if_pos z,if_pos (e.mp z)]
  · unfold incidence;rw [if_neg z,if_neg (fun m => z (e.mpr m))]

noncomputable def chartCount {n r k h : ℕ} (a : Sample (Cube (n+r)) k h) : ℝ :=
  (yes graph (splitSample n r k h a)).card

theorem chart_representation {n r k h : ℕ} (a : Sample (Cube (n+r)) k h) :
    (∑ f : Hom n r,incidence a (graphCarrier f))=chartCount a := by
  unfold chartCount
  rw [yes,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro f _
  have eqn := split_membership f a
  by_cases z : a∈rows k h (pulled f)
  · simp [incidence,graphCarrier,z,eqn.mp z]
  · have no : splitSample n r k h a∉rows k h (graph f) := fun m => z (eqn.mpr m)
    simp [incidence,graphCarrier,z,no]

theorem chart_average {n r k h : ℕ} (a : Sample (Cube (n+r)) k h) :
    (∑ g : Motion (n+r),chartCount ((motionSample (n+r) k h g).symm a)) =
    (Fintype.card (Motion (n+r)):ℝ)*((Fintype.card (Hom n r):ℝ)/(Fintype.card (Carrier (n+r) r):ℝ)*
      ∑ s : Carrier (n+r) r,incidence a s) := by
  letI : Nonempty (Carrier (n+r) r) := ⟨graphCarrier (0:Hom n r)⟩
  have chart (g : Motion (n+r)) : (∑ f : Hom n r,incidence a (g • graphCarrier f))=
      chartCount ((motionSample (n+r) k h g).symm a) := by
    simp_rw [move_incidence]
    exact chart_representation _
  simpa only [chart] using subfamily_average (G:=Motion (n+r)) carriers_transitive (incidence a) (@graphCarrier n r)

end Green51HiddenQuotientExperiments

#print axioms Green51HiddenQuotientExperiments.row_membership
#print axioms Green51HiddenQuotientExperiments.split_membership
#print axioms Green51HiddenQuotientExperiments.move_incidence
#print axioms Green51HiddenQuotientExperiments.chart_representation
#print axioms Green51HiddenQuotientExperiments.chart_average
