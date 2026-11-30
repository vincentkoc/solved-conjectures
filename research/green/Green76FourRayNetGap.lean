import Green76CardinalRayRectangles
import Green76DiagonalNetSums

/-! A four-ray input has a one-point weak net and needs at least three
input points for a strong net. -/

namespace Green76FourRayNetGap

open Finset Green76 Green76TranslatedRectangleNets Green76CardinalRayRectangles
  Green76DiagonalNetSums

theorem center {s k : ℕ} (small : s < k) :
    HitsRichRectangles k (univ.image (site (s := s))) {0} := by
  classical
  intro a b rich
  refine ⟨0,mem_singleton_self _,?_⟩
  by_contra no
  let T := (univ.image (site (s := s))).filter fun x => x ∈ Set.Icc a b
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_lt_of_lt small).trans_le rich)
  obtain ⟨src,h⟩ := mem_filter.mp hx
  obtain ⟨⟨i,t⟩,_,rfl⟩ := mem_image.mp src
  have sub : T ⊆ univ.image (fun u : Fin s => site (i,u)) := by
    intro z hz
    obtain ⟨srcZ,inZ⟩ := mem_filter.mp hz
    obtain ⟨⟨j,v⟩,_,rfl⟩ := mem_image.mp srcZ
    have eq : i = j := by
      by_contra diff
      exact no (common diff (show 0 < (t.val:ℝ)+1 by positivity)
        (show 0 < (v.val:ℝ)+1 by positivity) h inZ)
    subst j
    exact mem_image_of_mem _ (mem_univ v)
  have atMost : T.card ≤ s := (card_le_card sub).trans (card_image_le.trans (by simp))
  exact (Nat.not_le_of_lt small) (rich.trans atMost)

theorem three {s k : ℕ} (large : k ≤ 2*s) (B : Finset Point)
    (sub : B ⊆ univ.image (site (s := s)))
    (hit : HitsRichRectangles k (univ.image (site (s := s))) B) : 3 ≤ B.card := by
  classical
  by_contra! few
  have labels (x : B) : ∃ t : Fin 4 × Fin s, site t=x.val := by
    obtain ⟨t,_,h⟩ := mem_image.mp (sub x.2)
    exact ⟨t,h⟩
  choose v hv using labels
  let used := univ.image (fun x : B => (v x).1)
  have short : used.card ≤ B.card := card_image_le.trans (by simp)
  have missing : 2 ≤ usedᶜ.card := by
    rw [card_compl,Fintype.card_fin]
    omega
  have rich := (large.trans (Nat.mul_le_mul_right s missing)).trans_eq
    (section_card s usedᶜ).symm
  obtain ⟨x,hx,inBox⟩ := hit _ _ rich
  let z : B := ⟨x,hx⟩
  let w := v z
  have selected : w.1 ∈ usedᶜ := by
    apply (mask usedᶜ w.1 (show 0 < (w.2.val:ℝ)+1 by positivity)
      (show (w.2.val:ℝ)+1 ≤ s by exact_mod_cast w.2.isLt)).mp
    change site (v z) ∈ _
    rwa [hv]
  exact (mem_compl.mp selected) (mem_image_of_mem _ (mem_univ z))

theorem block {k c s : ℕ} (small : s < k) (large : k ≤ 2*s) (hc : 2 ≤ c) :
    Block k c (4*s) 3 1 := by
  let A := univ.image (site (s := s))
  have card : A.card = 4*s := by simp [A,card_image_of_injective _ site_inj]
  rw [←card]
  exact of_strong A (by omega) (three large) ⟨{0},by simp,center small⟩

end Green76FourRayNetGap

#print axioms Green76FourRayNetGap.center
#print axioms Green76FourRayNetGap.three
#print axioms Green76FourRayNetGap.block
