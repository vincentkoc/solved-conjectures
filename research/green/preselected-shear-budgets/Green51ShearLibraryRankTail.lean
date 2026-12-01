import Green51ShearLibraryRankLaw
import Green51BinaryRankLimitBounds
import Green51FiniteCorrectionTails

/-! # Geometric upper bound on failure with spare shear generators -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51BalancedOmissions
open Green51RepairCapacity Green51ConditionalPlaneRanks
open scoped Classical BigOperators Topology

namespace Green51ShearLibraries

theorem missing_product (b s : ℕ) :
    1-finiteProduct b s ≤ (1/2:ℝ)^b - (1/2:ℝ)^(b+s) := by
  induction s with
  | zero => simp [finiteProduct]
  | succ s ih =>
    have step : finiteProduct b (s+1)=finiteProduct b s*(1-(1/2:ℝ)^(b+1+s)) :=
      prod_range_succ _ _
    rw [step, show b+1+s = (b+s)+1 by omega, show b+(s+1)=(b+s)+1 by omega,pow_succ]
    have unit := (product_unit b s).2
    have pos : 0≤(1/2:ℝ)^(b+s) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right unit pos]

theorem complement_probability {X : Type*} [Fintype X] [Nonempty X] (P : X → Prop) :
    event_mean (fun x => ¬P x)=1-event_mean P := by
  classical
  have eq : event_mean P + event_mean (fun x => ¬P x)=1 := by
    unfold event_mean
    rw [←add_mean]
    calc
      _ = finite_mean (fun _ : X => (1:ℝ)) := by
        apply congrArg finite_mean
        funext x
        by_cases h : P x <;> simp [h]
      _ = 1 := finite_mean_const 1
  linarith

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem slack_bound (S : Finset (K×K)) (ind : LinearIndependent F (fun i : S => i.val.1))
    (w : F) {t b : ℕ} (slack : S.card+b≤t) :
    event_mean (fun B : Fin t → K => ¬controls S (library B) w) ≤ (1/2:ℝ)^b := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : S.card≤t)
  have success : event_mean (fun B : Fin (S.card+l) → K => controls S (library B) w) = finiteProduct l S.card :=
    fixed_library_law S ind w l
  rw [complement_probability,success]
  have err := missing_product l S.card
  have non : 0≤(1/2:ℝ)^(l+S.card) := by positivity
  have compare : (1/2:ℝ)^l≤(1/2:ℝ)^b := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

end Green51ShearLibraries

#print axioms Green51ShearLibraries.missing_product
#print axioms Green51ShearLibraries.complement_probability
#print axioms Green51ShearLibraries.slack_bound
