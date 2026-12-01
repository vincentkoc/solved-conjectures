import Green70LayerSizeProfile

/-! # Extending prescribed inner cliques to extreme vertices -/

namespace Green70PrescribedCliqueExtension

open Green70ExtremeLayerGeometry Green70LayerSizeProfile
open scoped Classical

theorem extend_inner {P Q T : Finset Point} (hc : AmbientClosed P Q)
    (ht : T ⊆ core Q) (hv : (T : Set Point).Pairwise (Sees P)) :
    ∃ S ⊆ vertices Q, ((T ∪ S : Finset Point) : Set Point).Pairwise (Sees P) ∧
      (vertices Q).card ≤ T.card*((core Q).card-1) + S.card*((core Q).card+1) := by
  classical
  let E := vertices Q
  let B (x : Point) := E.filter (fun y => x ≠ y ∧ ¬ Sees P x y)
  let bad := T.biUnion B
  let good := E \ bad
  have hbad : bad ⊆ E := by
    intro y hy
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_filter.mp hx).1
  have bad_bound : bad.card ≤ T.card*((core Q).card-1) := by
    calc
      bad.card ≤ ∑ x ∈ T, (B x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ T, ((core Q).card-1) := by
        apply Finset.sum_le_sum
        intro x hx
        have hxc := ht hx
        have he := blocked_from_point hc (Finset.mem_sdiff.mp hxc).1
        rwa [Finset.card_erase_of_mem hxc] at he
      _ = _ := by simp
  have hgood : good ⊆ E := Finset.sdiff_subset
  have deg (x : Point) (hx : x ∈ good) :
      (good.filter (fun y => x ≠ y ∧ ¬ Sees P x y)).card ≤ (core Q).card :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hgood)).trans (blocked_neighbours hc (hgood hx))
  obtain ⟨S,hS,hpair,hsize⟩ := Green70VisiblePatchCover.exists_patch good (Sees P)
    (fun he => sees_symm he) (core Q).card deg
  have cross (x : Point) (hx : x ∈ T) (y : Point) (hy : y ∈ S) : Sees P x y := by
    have hg := Finset.mem_sdiff.mp (hS hy)
    have hne : x ≠ y := by
      rintro rfl
      exact (Finset.mem_sdiff.mp (ht hx)).2 hg.1
    by_contra hn
    exact hg.2 (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hg.1,hne,hn⟩⟩)
  refine ⟨S,hS.trans hgood,?_,?_⟩
  · intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hv hx hy hne
    · exact cross x hx y hy
    · exact sees_symm (cross y hy x hx)
    · exact hpair hx hy hne
  · have he := Finset.card_sdiff_add_card_eq_card hbad
    change good.card + bad.card = (vertices Q).card at he
    omega

theorem charged_bound {P Q T : Finset Point} (hc : AmbientClosed P Q)
    (ht : T ⊆ core Q) (hv : (T : Set Point).Pairwise (Sees P)) :
    (vertices Q).card + 2*T.card ≤ visibleSize P Q*((core Q).card+1) := by
  obtain ⟨S,hS,hv',hs⟩ := extend_inner hc ht hv
  have hd : Disjoint T S := Finset.disjoint_left.mpr
    (fun x hx hy => (Finset.mem_sdiff.mp (ht hx)).2 (hS hy))
  have hSQ : vertices Q ⊆ Q := Finset.filter_subset ..
  have hm := le_visibleSize (Finset.union_subset (ht.trans Finset.sdiff_subset) (hS.trans hSQ)) hv'
  rw [Finset.card_union_of_disjoint hd] at hm
  have hb := Nat.mul_le_mul_right ((core Q).card+1) hm
  have ht' := Finset.card_le_card ht
  cases hb' : (core Q).card with
  | zero =>
    have hz : T.card = 0 := by omega
    simp [hb',hz] at hs hb ⊢
    omega
  | succ b => rw [hb'] at hs hb; simp only [Nat.add_sub_cancel] at hs; nlinarith only [hs,hb]

end Green70PrescribedCliqueExtension

#print axioms Green70PrescribedCliqueExtension.extend_inner
#print axioms Green70PrescribedCliqueExtension.charged_bound
