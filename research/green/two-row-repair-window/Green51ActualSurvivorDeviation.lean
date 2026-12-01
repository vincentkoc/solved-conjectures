import Green51SparseOrbitLabelLaw
import Green51FiniteCorrectionTails
import Green51PuncturedTraceMoments

/-! # A lower-tail estimate for the number of labelled omissions in the actual cubic sample -/

open scoped Pointwise

open Finset Green51FibreBalance Green51BalancedOmissions Green51LabelledOmissions Green51RandomCubicWindow
open Green51RandomFrobeniusShears Green51EvenRelationCovers Green51SparseOrbitCounts
open scoped Classical BigOperators

namespace Green51RepairCapacity

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem row_count_eq (D : Finset (K×K)) (w : F) {n : ℕ} (v : Fin n → Kˣ×K) :
    (rowLabels D w v).card=survivors D (fun p => event (Fin n) p w) (sampleCoordinates v) := by
  classical
  unfold survivors
  apply congrArg Finset.card
  ext p
  simp only [row_label_test,mem_filter]
  apply and_congr_right
  intro _
  simp only [event,Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  simp only [rowSet,mem_filter,mem_univ,true_and,normalized_trace]

theorem row_moments (D : Finset (K×K)) (nz : ∀ p∈D,p.1≠0) (w : F) (n : ℕ) :
    let C := fun v : Fin n → Kˣ×K => ((rowLabels D w v).card:ℝ)
    let μ := (D.card:ℝ)*rate n
    finite_mean C=μ ∧ finite_mean (fun v => (C v)^2)≤μ*(μ+1) := by
  let r := fun v : Fin n → Kˣ×K => survivors D (fun p => event (Fin n) p w) v
  have ⟨a,b⟩ := moments (Fin n) D nz w
  have aa := (Rat.cast_inj (α:=ℝ)).mpr a
  have bb := (Rat.cast_le (K:=ℝ)).mpr b
  push_cast at aa bb
  have instances : (fun a b : Fin n => Classical.propDecidable (a=b))=instDecidableEqFin n := Subsingleton.elim _ _
  rw [instances] at aa bb
  have base : finite_mean (fun u => (r u:ℝ))=(D.card:ℝ)*rate n ∧
      finite_mean (fun u => (r u:ℝ)^2)≤((D.card:ℝ)*rate n)*((D.card:ℝ)*rate n+1) := by
    simpa only [finite_mean,r,rate,Fintype.card_fun,Fintype.card_fin,one_div_pow] using And.intro aa bb
  dsimp only
  simp_rw [row_count_eq]
  constructor
  · exact (finite_mean_equiv sampleCoordinates (fun u => (r u:ℝ))).trans base.1
  · exact le_of_eq_of_le (finite_mean_equiv sampleCoordinates (fun u => (r u:ℝ)^2)) base.2

theorem lower_survivors (D : Finset (K×K)) (nz : ∀ p∈D,p.1≠0) (w : F) (n k : ℕ)
    (gap : (k:ℝ)<(D.card:ℝ)*rate n) :
    event_mean (fun v : Fin n → Kˣ×K => (rowLabels D w v).card<k) ≤
      (D.card:ℝ)*rate n/((D.card:ℝ)*rate n-k)^2 := by
  obtain ⟨first,second⟩ := row_moments D nz w n
  simpa only [Nat.cast_lt] using lower_from_moments (fun v : Fin n → Kˣ×K => ((rowLabels D w v).card:ℝ)) gap first second

end Green51RepairCapacity

#print axioms Green51RepairCapacity.row_count_eq
#print axioms Green51RepairCapacity.row_moments
#print axioms Green51RepairCapacity.lower_survivors
