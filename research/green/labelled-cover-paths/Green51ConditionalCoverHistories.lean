import Green51PhysicalCubicPrefixHistories
import Green51BoundedTransitionComparison

/-! # Exact conditional futures and an error bound independent of the horizon -/

open scoped Pointwise

open Finset Green51FibreBalance Green51BalancedOmissions Green51LabelledOmissions
open Green51RandomCubicWindow Green51PowerOrbitOptima
open scoped Classical

namespace Green51LabelledCoverPaths

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def idealChance (d : ℕ) (S : Finset (K×K)) (w : F) {L : ℕ}
    (P : (Fin (L+1) → Finset (K×K)) → Prop) : ℝ :=
  event_mean (fun bits => P (liftedHistory d S w bits))

theorem prescribed_future {m n L : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (e : ℕ) (z : Fin n → K) (v : Fin n → Kˣ×K) (a : Fin L → Kˣ)
    (c : (Fin L → K) → Fin L → K) (P : (Fin (L+1) → Finset (K×K)) → Prop) :
    let d := 2^(e+m)-3
    let w := -(Algebra.trace F K 1+1)
    let S := rowLabels (cells K d) w v
    ¬weakProjection (orbit K d) univ S →
      event_mean (fun b => P (physicalHistory e z v a b (c b))) = idealChance d S w P := by
  let d := 2^(e+m)-3
  let w := -(Algebra.trace F K 1+1)
  let S := rowLabels (cells K d) w v
  change ¬weakProjection (orbit K d) univ S → _
  intro good
  have sub : S ⊆ (orbit K d) ×ˢ univ := fun p hp => ((row_label_test _ _ _ _).mp hp).1
  change event_mean (fun b => P (physicalHistory e z v a b (c b))) = _
  simp_rw [physical_history_eq hm dim]
  exact future_word_uniform (orbit K d) S sub good a (fun bits => P (liftedHistory d S w bits))

theorem physical_history_error {m n L : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (e : ℕ) (z : (Fin n → Kˣ×K) → Fin n → K)
    (a : (Fin n → Kˣ×K) → Fin L → Kˣ) (c : (Fin n → Kˣ×K) → (Fin L → K) → Fin L → K)
    (P : (Fin (L+1) → Finset (K×K)) → Prop) :
    let d := 2^(e+m)-3
    let w := -(Algebra.trace F K 1+1)
    let Y := rowLabels (n:=n) (cells K d) w
    let Z := coinSet (cells K d) n
    |event_mean (fun p : (Fin n → Kˣ×K)×(Fin L → K) =>
      P (physicalHistory e (z p.1) p.1 (a p.1) p.2 (c p.1 p.2))) -
      finite_mean (fun u => idealChance d (Z u) w P)| ≤
      event_mean (fun v => weakProjection (orbit K d) univ (Y v)) + variation Y Z := by
  let d := 2^(e+m)-3
  let w := -(Algebra.trace F K 1+1)
  let Y := rowLabels (n:=n) (cells K d) w
  let Z := coinSet (cells K d) n
  let f := fun v => event_mean (fun b => P (physicalHistory e (z v) v (a v) b (c v b)))
  let g := fun S => idealChance d S w P
  have prod : event_mean (fun p : (Fin n → Kˣ×K)×(Fin L → K) =>
      P (physicalHistory e (z p.1) p.1 (a p.1) p.2 (c p.1 p.2))) = finite_mean f := by
    unfold event_mean f
    exact product_mean (fun v b => if P (physicalHistory e (z v) v (a v) b (c v b)) then 1 else 0)
  have unit (S : Finset (K×K)) : 0≤g S ∧ g S≤1 := event_unit _
  have step := bad_event_error (fun v => weakProjection (orbit K d) univ (Y v))
    f (fun v => g (Y v)) (fun v => event_unit _) (fun v => unit _) (fun v => prescribed_future hm dim e (z v) v (a v) (c v) P)
  have start := kernel_contract Y Z g unit
  rw [prod]
  exact (abs_sub_le _ (finite_mean (fun v => g (Y v))) _).trans (add_le_add step start)

end Green51LabelledCoverPaths

#print axioms Green51LabelledCoverPaths.idealChance
#print axioms Green51LabelledCoverPaths.prescribed_future
#print axioms Green51LabelledCoverPaths.physical_history_error
