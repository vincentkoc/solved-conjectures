import Green51OddRowKneserBound
import Green51LiftedRootShadows

/-! # Root counts near the largest size for periodic binary targets -/

open scoped Pointwise

open Finset Green51HyperplaneRoots
open scoped Classical Pointwise

namespace Green51PeriodicRoots

variable {Q H G : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
  [AddCommGroup H] [Fintype H] [DecidableEq H]
  [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G] [Fintype G]

theorem lifted_maximum (S : Finset Q) {M : ℕ}
    (maximal : IsGreatest {k : ℕ | ∃ B : Finset Q,B+B=S ∧ B.card=k} M) :
    IsGreatest {k : ℕ | ∃ A : Finset (Q × H),A+A=lift S ∧ A.card=k} (M*Fintype.card H) := by
  obtain ⟨B,hit,sz⟩ := maximal.1
  refine ⟨⟨lift B,(lift_double B).trans (congrArg lift hit),by rw [lift_card,sz]⟩,?_⟩
  rintro k ⟨A,eq,rfl⟩
  have up := maximal.2 (show (proj A).card ∈ {k : ℕ | ∃ B : Finset Q,B+B=S ∧ B.card=k} from
    ⟨proj A,projection_root A eq,rfl⟩)
  have inc := card_le_card (subset_lift A)
  rw [lift_card] at inc
  exact inc.trans (Nat.mul_le_mul_right _ up)

theorem periodic_spectrum (B : Finset G) (live : B.Nonempty) (full : B+B=univ)
    {j : ℕ} (hj : j < Fintype.card H) :
    let M := B.card+B.addStab.card
    (level (lift (H := H) (slab univ B)) (M*Fintype.card H-j)).card =
      (level (slab univ B) M).card * (M*Fintype.card H).choose j := by
  have a := card_pos.mpr live
  have b := card_pos.mpr (show B.addStab.Nonempty from ⟨0,(period_add B live).1⟩)
  exact shadow_count (fun x => Prod.ext (CharTwo.add_self_eq_zero x.1) (ZModModule.add_self x.2))
    (slab univ B) (fun A h => slab_upper live A h) (by omega) hj

theorem sparse_odd_mask (D : Finset G) (small : 2*D.card < Fintype.card G) :
    IsGreatest {k : ℕ | ∃ A : Finset (ZMod 2 × G),A+A=slab univ Dᶜ ∧ A.card=k}
      (Fintype.card G-D.card+Dᶜ.addStab.card) := by
  have sz : Dᶜ.card = Fintype.card G-D.card := card_compl _
  have live : Dᶜ.Nonempty := card_pos.mp (by omega)
  have full : Dᶜ+Dᶜ=univ := eq_univ_of_forall (dense_pair Dᶜ Dᶜ (by omega))
  simpa only [sz] using slab_maximum Dᶜ live full

theorem full_fibre_counterexample [Nonempty H] :
    ∃ A : Finset (ZMod 2 × H),A ⊆ lift (univ : Finset (ZMod 2)) ∧
      (lift (univ : Finset (ZMod 2)) \ A).card = Fintype.card H ∧
      A+A ≠ lift (univ : Finset (ZMod 2)) := by
  let A := lift (H := H) ({0} : Finset (ZMod 2))
  have sub : A ⊆ lift (univ : Finset (ZMod 2)) := fun _ _ => lift_mem.mpr (mem_univ _)
  refine ⟨A,sub,?_,?_⟩
  · rw [card_sdiff_of_subset sub,lift_card,show A.card = Fintype.card H by simp [A,lift_card],card_univ,ZMod.card]
    omega
  · intro eq
    have hit : ((1 : ZMod 2),(0 : H)) ∈ A+A := eq ▸ lift_mem.mpr (mem_univ _)
    rw [show A+A=lift (H := H) (({0} : Finset (ZMod 2))+{0}) from lift_double _] at hit
    have h := lift_mem.mp hit
    change (1 : ZMod 2) ∈ ({0} : Finset (ZMod 2))+{0} at h
    simp at h

end Green51PeriodicRoots

#print axioms Green51PeriodicRoots.lifted_maximum
#print axioms Green51PeriodicRoots.periodic_spectrum
#print axioms Green51PeriodicRoots.sparse_odd_mask
#print axioms Green51PeriodicRoots.full_fibre_counterexample
