import Green51FiniteShuffleAverages
import Green51ResidualPermutationCells

/-! # Exact sample law for the next colour after relabelling the unused domain -/

open scoped Pointwise

open Finset Green51PartitionFailure
open scoped Classical
namespace Green51BalancedOmissions
variable {X : Type*} [DecidableEq X]

noncomputable def event_mean {Y : Type*} [Fintype Y] (P : Y → Prop) : ℝ :=
  finite_mean (fun y => if P y then 1 else 0)

noncomputable def subset_fraction (A : Finset X) (k : ℕ) (P : Finset X → Prop) : ℝ :=
  (((A.powersetCard k).filter P).card:ℝ)/(A.card.choose k:ℝ)

theorem subset_fraction_map {Y : Type*} [DecidableEq Y] (R : Finset X) (e : X ↪ Y)
    (k : ℕ) (P : Finset Y → Prop) :
    subset_fraction R k (fun B => P (B.map e))=subset_fraction (R.map e) k P := by
  classical
  unfold subset_fraction
  rw [powersetCard_map,filter_map,card_map,card_map]
  rfl

theorem event_mean_cell (A : Finset X) (P : Equiv.Perm A → Prop) :
    event_mean P=perm_fraction A P := by
  classical
  simp [event_mean,finite_mean,perm_fraction,perm_count,←Finset.sum_filter]

theorem residual_sample (R C : Finset X) (sub : C⊆R) (g : Equiv.Perm X) (P : Finset X → Prop) :
    event_mean (fun h : Equiv.Perm R => P (C.map (g*residual_shuffle R h).toEmbedding))=
      subset_fraction (R.map g.toEmbedding) C.card P := by
  classical
  let C' := C.subtype (·∈R)
  have sc : C'.card=C.card := by
    let e : R ↪ X := Function.Embedding.subtype _
    have eq' : C'.map e=C := subtype_map_of_mem fun x hx => sub hx
    rw [←eq',card_map]
  have transport (h : Equiv.Perm R) :
      C.map (g*residual_shuffle R h).toEmbedding=(relabel_cell R h C').map g.toEmbedding := by
    rw [←shuffle_image R C sub,map_map]
    rfl
  simp_rw [transport]
  rw [event_mean_cell,fraction_cell R C' (fun B => P (B.map g.toEmbedding))]
  change subset_fraction R C'.card (fun B => P (B.map g.toEmbedding))=_
  rw [sc,subset_fraction_map]

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.event_mean
#print axioms Green51BalancedOmissions.subset_fraction
#print axioms Green51BalancedOmissions.subset_fraction_map
#print axioms Green51BalancedOmissions.event_mean_cell
#print axioms Green51BalancedOmissions.residual_sample
