import BinaryMatchingDirectionProfiles

/-! Exactly one matching per affine square realizes a given two-edge change. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

open Finset

variable {V : Type*} [AddCommGroup V] [Fintype V]

theorem switched_eq (two : ∀ v : V, v+v=0) {a b : V} (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : b ≠ a) (x y : V) :
    switchSquare two ha hb x = switchSquare two ha hb y ↔ x ∈ square a b y := by
  classical
  rw [square_mem_iff two]
  constructor
  · intro eq
    rw [← switch_moved two ha hb hba x,eq,switch_moved two ha hb hba y]
  · intro eq
    apply Pairing.ext
    funext z
    simp [switchSquare,eq]

open Classical in
theorem switch_image_card (two : ∀ v : V, v+v=0) {a b : V} (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : b ≠ a) :
    (univ.image (switchSquare two ha hb)).card = Fintype.card V / 4 := by
  let f := switchSquare two ha hb
  have fiber (y : Pairing V) (hy : y ∈ univ.image f) :
      (univ.filter (fun x => f x=y)).card = 4 := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    have eq : univ.filter (fun x => f x=f z) = square a b z := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
      exact switched_eq two ha hb hba x z
    rw [eq,geometric_square_card two ha hb hba]
  have total := card_eq_sum_card_image f univ
  rw [card_univ,sum_congr rfl fiber,sum_const,nsmul_eq_mul] at total
  change (univ.image f).card = Fintype.card V / 4
  rw [total,Nat.mul_div_cancel _ (by decide : 0<4)]
  simp

theorem square_representation (two : ∀ v : V, v+v=0) {a : V} (ha : a ≠ 0) {f : Pairing V}
    (hc : (directionProfile f (translate two ha)).degree=4) :
    ∃ (b x : V) (hb : b ≠ 0), b ≠ a ∧ f = switchSquare two ha hb x := by
  rw [degree_profile] at hc
  have pos : (moved f (translate two ha)).Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := pos
  obtain ⟨b,hb,hba,eq⟩ := classified_at_four two ha f hc hx
  exact ⟨b,x,hb,hba,eq⟩

open Classical in
theorem local_two_edge_count (two : ∀ v : V, v+v=0) {a : V} (ha : a ≠ 0) (b : V) :
    (univ.filter (fun f : Pairing V => directionProfile f (translate two ha) =
      Finsupp.single b 4)).card = if b=0 ∨ b=a then 0 else Fintype.card V / 4 := by
  let base := translate two ha
  have desc (f : Pairing V) (wf : directionProfile f base = Finsupp.single b 4) :
      ∃ (x : V) (hb : b ≠ 0), b ≠ a ∧ f = switchSquare two ha hb x := by
    have dc : (directionProfile f base).degree=4 := by rw [wf,Finsupp.degree_single]
    obtain ⟨c,x,hc,hca,rfl⟩ := square_representation two ha dc
    rw [show base = translate two ha from rfl,switch_profile two ha hc hca] at wf
    have same : c=b := by
      simpa [Finsupp.single_eq_single_iff] using wf
    subst c
    exact ⟨x,hc,hca,rfl⟩
  split_ifs with bad
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro f h
    obtain ⟨_,hb,hba,_⟩ := desc f (mem_filter.mp h).2
    exact bad.elim hb hba
  · push Not at bad
    rw [← switch_image_card two ha bad.1 bad.2]
    congr 1
    ext f
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      obtain ⟨x,_,_,rfl⟩ := desc f h
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact switch_profile two ha bad.1 bad.2 x

#print axioms Arxiv.«2607.08630».ProfileCounts.switch_image_card
#print axioms Arxiv.«2607.08630».ProfileCounts.square_representation
#print axioms Arxiv.«2607.08630».ProfileCounts.local_two_edge_count

end Arxiv.«2607.08630».ProfileCounts
