import Green70VisiblePatchCover
import Green70ExtremeLayerGeometry

/-! # Layer sizes and visibility in the original point set -/

namespace Green70LayerSizeProfile

open Green70ExtremeLayerGeometry
open scoped Classical

noncomputable def visibleSize (P E : Finset Point) : ℕ :=
  (E.powerset.filter (fun (S : Finset Point) => (S : Set Point).Pairwise (Sees P))).sup Finset.card

theorem le_visibleSize {P E S : Finset Point} (hs : S ⊆ E)
    (hv : (S : Set Point).Pairwise (Sees P)) : S.card ≤ visibleSize P E :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hv⟩)

theorem visibleSize_le {P E : Finset Point} {w : ℕ}
    (h : ∀ S ⊆ E, (S : Set Point).Pairwise (Sees P) → S.card ≤ w) : visibleSize P E ≤ w := by
  apply Finset.sup_le
  intro S hS
  obtain ⟨hs,hv⟩ := Finset.mem_filter.mp hS
  exact h S (Finset.mem_powerset.mp hs) hv

theorem attained (P E : Finset Point) :
    ∃ S ⊆ E, (S : Set Point).Pairwise (Sees P) ∧ S.card = visibleSize P E := by
  classical
  let F : Finset (Finset Point) := E.powerset.filter
    (fun (S : Finset Point) => (S : Set Point).Pairwise (Sees P))
  have hF : F.Nonempty := ⟨∅,by simp [F]⟩
  obtain ⟨S,hS,hmax⟩ := F.exists_max_image Finset.card hF
  obtain ⟨hs,hv⟩ := Finset.mem_filter.mp hS
  refine ⟨S,Finset.mem_powerset.mp hs,hv,le_antisymm (le_visibleSize (Finset.mem_powerset.mp hs) hv) ?_⟩
  exact visibleSize_le (fun T hT ht => hmax T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT,ht⟩))

theorem mono {P E F : Finset Point} (h : E ⊆ F) : visibleSize P E ≤ visibleSize P F :=
  visibleSize_le (fun _ hs hv => le_visibleSize (hs.trans h) hv)

theorem one_layer {P Q : Finset Point} (h : AmbientClosed P Q) :
    Q.card+1 ≤ (visibleSize P (vertices Q)+1)*((core Q).card+1) := by
  classical
  obtain ⟨S,hs,hv,hc⟩ := Green70VisiblePatchCover.exists_patch (vertices Q) (Sees P)
    (fun hh => sees_symm hh) (core Q).card (fun _ hx => blocked_neighbours h hx)
  have he := (Finset.card_sdiff_add_card_eq_card (t := Q) (s := vertices Q) (Finset.filter_subset ..))
  change (core Q).card + (vertices Q).card = Q.card at he
  have hb := hc.trans (Nat.mul_le_mul_right _ (le_visibleSize hs hv))
  nlinarith

noncomputable def after : ℕ → Finset Point → Finset Point
  | 0, Q => Q
  | h+1, Q => after h (core Q)

noncomputable def profileProduct (P : Finset Point) : ℕ → Finset Point → ℕ
  | 0, _ => 1
  | h+1, Q => (visibleSize P (vertices Q)+1)*profileProduct P h (core Q)

theorem profile_bound (P : Finset Point) (h : ℕ) (Q : Finset Point) (hc : AmbientClosed P Q) :
    Q.card+1 ≤ profileProduct P h Q * ((after h Q).card+1) := by
  induction h generalizing Q with
  | zero => simp [profileProduct,after]
  | succ h ih =>
    calc
      _ ≤ _ := one_layer hc
      _ ≤ (visibleSize P (vertices Q)+1)*(profileProduct P h (core Q)*((after h (core Q)).card+1)) :=
        Nat.mul_le_mul_left _ (ih _ (closed_core hc))
      _ = _ := by simp [profileProduct,after,Nat.mul_assoc]

theorem profile_le_power (P : Finset Point) (h : ℕ) {Q : Finset Point} (hs : Q ⊆ P) :
    profileProduct P h Q ≤ (visibleSize P P+1)^h := by
  induction h generalizing Q with
  | zero => simp [profileProduct]
  | succ h ih =>
    have he : vertices Q ⊆ Q := Finset.filter_subset _ _
    have hm := mono (P := P) (E := vertices Q) (F := P) (he.trans hs)
    have hh := ih (Q := core Q) (Finset.sdiff_subset.trans hs)
    simpa [profileProduct,pow_succ',after] using Nat.mul_le_mul (Nat.succ_le_succ hm) hh

end Green70LayerSizeProfile

#print axioms Green70LayerSizeProfile.visibleSize
#print axioms Green70LayerSizeProfile.le_visibleSize
#print axioms Green70LayerSizeProfile.visibleSize_le
#print axioms Green70LayerSizeProfile.attained
#print axioms Green70LayerSizeProfile.mono
#print axioms Green70LayerSizeProfile.one_layer
#print axioms Green70LayerSizeProfile.after
#print axioms Green70LayerSizeProfile.profileProduct
#print axioms Green70LayerSizeProfile.profile_bound
#print axioms Green70LayerSizeProfile.profile_le_power
