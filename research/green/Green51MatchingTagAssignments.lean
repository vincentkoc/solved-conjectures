import Green51SixMatchingFrequencies
import Green51TwoTagFrequencies
import Green51SharedCoordinateBudget

/-! # Nonzero frequencies and the global matching support -/

open Finset Green51SixBlocks
namespace Green51MatchingFrequency
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

def edgeTint (x : Assignment) (e : Edge) : Tag :=
  ∑ j, if edgeAt x.1 j=e then tint x.2 j else 0

theorem edge_tint_eq (x : Assignment) (j : Fin 3) : edgeTint x (edgeAt x.1 j)=tint x.2 j := by
  unfold edgeTint
  rw [sum_eq_single j (fun k _ ne => if_neg (fun h => ne (edgeAt_inj _ _ _ h)))
    (fun no => (no (mem_univ j)).elim), if_pos rfl]

theorem selected_nonzero (x : Assignment) {e : Edge} (he : e ∈ matching x.1) : edgeTint x e ≠ 0 := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp he
  rw [edge_tint_eq]
  exact (by decide +kernel : ∀ r j, tint r j ≠ 0) _ _

def localSignal (Q : ι → Edge → Finset β) (b : ι) (z : β) (x : Assignment) :=
  markSum (fun e => decide (z ∈ Q b e)) x

theorem matching_signal (Q : ι → Edge → Finset β) (x : ι → Assignment) (z : β) :
    signal (pack (fun b => matching (x b).1)) (fun p : Row ι => Q p.1 p.2)
      (fun p => edgeTint (x p.1) p.2) z = ∑ b, localSignal Q b z (x b) := by
  rw [signal, pack, sum_sigma]
  apply sum_congr rfl
  intro b _
  simp only [matching, localSignal, markSum, signal3, decide_eq_true_eq]
  rw [sum_image (fun j _ k _ h => edgeAt_inj _ j k h)]
  simp only [edge_tint_eq]

theorem dead_cap (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (grow : Expands Q) (x : ι → Assignment) :
    (Z.filter (fun z => (∑ b, localSignal Q b z (x b))=0)).card ≤ Z.card - 3 * Fintype.card ι := by
  classical
  let M := pack fun b => matching (x b).1
  have hm : IsBlockMatching M := pack_matching _ (fun b => (factors _).2)
  have hit := signal_support Z M (fun p : Row ι => Q p.1 p.2) (fun p => edgeTint (x p.1) p.2)
    (fun p _ => sub p.1 p.2) (fun p hp => selected_nonzero _ (mem_sigma.mp hp).2)
    (fun T ht => grow T (matching_subset hm ht))
  have num : M.card=3 * Fintype.card ι := by
    simp only [M, card_pack, (factors _).1, sum_const, card_univ, smul_eq_mul, mul_comm]
  rw [num] at hit
  simp only [M, matching_signal] at hit
  let A := Z.filter fun z => (∑ b, localSignal Q b z (x b))=0
  let B := Z.filter fun z => (∑ b, localSignal Q b z (x b)) ≠ 0
  have dj : Disjoint A B := disjoint_left.mpr (fun z ha hb => (mem_filter.mp hb).2 (mem_filter.mp ha).2)
  have part := card_le_card (show A ∪ B ⊆ Z from union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint dj] at part
  change 3 * Fintype.card ι ≤ B.card at hit
  change A.card ≤ _
  omega

theorem paired_choices (Q : ι → Edge → Finset β) (i j : ι) (z : β) {e f : Edge}
    (hi : z ∈ Q i e) (hj : z ∈ Q j f) (t : Tag) :
    10935 ≤ countPairs (localSignal Q i z) (localSignal Q j z) t := by
  let m (b : ι) (e : Edge) := decide (z ∈ Q b e)
  let u (b : ι) := freq (m b) (1, 0)
  have eq (b : ι) (s : Tag) (ne : s ≠ 0) : hist (localSignal Q b z) s=u b :=
    (freq_eq (m b) s).symm.trans (three_equidistributed _ _ ne)
  have floorI : 27 ≤ u i := colour_floor (m i) (e := e) (decide_eq_true hi) (by decide)
  have floorJ : 27 ≤ u j := colour_floor (m j) (e := f) (decide_eq_true hj) (by decide)
  exact pair_hist_floor _ _ 27 _ _ (eq i) (eq j) (by norm_num [Assignment, Factor, Palette, Fintype.card_prod]) (by norm_num [Assignment, Factor, Palette, Fintype.card_prod]) floorI floorJ t

end Green51MatchingFrequency
#print axioms Green51MatchingFrequency.edgeTint
#print axioms Green51MatchingFrequency.edge_tint_eq
#print axioms Green51MatchingFrequency.selected_nonzero
#print axioms Green51MatchingFrequency.localSignal
#print axioms Green51MatchingFrequency.matching_signal
#print axioms Green51MatchingFrequency.dead_cap
#print axioms Green51MatchingFrequency.paired_choices
