import Green51UniformEvaluationRows
import Green51FixedSignalIncidence

/-! # Uniquely determined hyperplanes and the uniform linear observation matrix -/

open scoped Pointwise

namespace Green51AdaptiveFlatIdentification
open Finset Green53BasisHoles Green51HiddenFlatSampling Green51ConditionalPlaneRanks Module
open scoped Classical
attribute [local instance] matrixFintype

noncomputable def isolated {d : ℕ} (h : ℕ) (D : Finset (Cube d)) :=
  (univ : Finset (Fin h → Cube d)).filter (fun a => (votes (fun H : ↥(avoiding D) => H.val) a).card=1)

theorem one_vote_iff {d h : ℕ} (D : Finset (Cube d)) {w : Cube d} (hw : w∈D) (hp : 0< h) (a : Fin h → Cube d) :
    a∈isolated h D ↔ evaluations h D w (fun j => a j-w)∈singletonRows (fun _ : Fin h => (1:ZMod 2)) := by
  simp only [isolated,singletonRows,mem_filter,mem_univ,true_and,vote_fibre D hw hp a]
  have eq : (univ.filter (fun f : normalSpace D w => row D w a f=signal))=
      (univ.filter (fun f : normalSpace D w => evaluations h D w (fun j => a j-w) f=fun _ => 1)) := by
    ext f
    simp only [mem_filter,mem_univ,true_and,original_signal]
  rw [eq]

theorem unique_events {d h : ℕ} (D : Finset (Cube d)) {w : Cube d} (hw : w∈D) (hp : 0< h) :
    (isolated h D).card*Fintype.card (normalSpace D w →ₗ[ZMod 2] Cube h)=
    (singletonRows (V:=normalSpace D w) (fun _ : Fin h => (1:ZMod 2))).card*Fintype.card (Fin h → Cube d) := by
  let T := singletonRows (V:=normalSpace D w) (fun _ : Fin h => (1:ZMod 2))
  have eq : isolated h D=univ.filter (fun a => evaluations h D w (fun j => a j-w)∈T) := by
    ext a
    rw [mem_filter]
    simpa only [mem_univ,true_and] using one_vote_iff D hw hp a
  rw [eq]
  exact count_matrix_event h D w T

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

theorem uniform_linear_count (h : ℕ) :
    Nat.card (V →ₗ[ZMod 2] Cube h)=(2^h)^finrank (ZMod 2) V := by
  let b := Module.finBasis (ZMod 2) V
  rw [Nat.card_congr (b.constr (M':=Cube h) (ZMod 2)).symm.toEquiv]
  simp [Cube,Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card]

theorem injection_fraction (h : ℕ) (room : finrank (ZMod 2) V≤ h) :
    (Nat.card (Embed V h):ℝ)/(Nat.card (V →ₗ[ZMod 2] Cube h):ℝ)=iidFull (finrank (ZMod 2) V) h := by
  let m := finrank (ZMod 2) V
  unfold iidFull
  rw [full_count room,←embedding_count h room,uniform_linear_count]
  push_cast
  rw [pow_succ,←pow_mul,←pow_mul,Nat.mul_comm h (finrank (ZMod 2) V)]
  field_simp

end Green51AdaptiveFlatIdentification

#print axioms Green51AdaptiveFlatIdentification.one_vote_iff
#print axioms Green51AdaptiveFlatIdentification.unique_events
#print axioms Green51AdaptiveFlatIdentification.uniform_linear_count
#print axioms Green51AdaptiveFlatIdentification.injection_fraction
