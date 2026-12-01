import Erdos722TwoPoleSectionEncoding

/-! The exact point, pair and triple rows after deleting two poles of a Steiner quintet design. -/
namespace Erdos722.FortyOneCompletion
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

def poleTags (c : Finset X → Bool) (B : Finset X) : Finset Bool :=
  if B.card=3 then univ else if B.card=4 then {c B} else ∅

structure LabelledRows (D : Finset (Finset X)) (c : Finset X → Bool) : Prop where
  sizes : ∀ B∈D,B.card=3 ∨ B.card=4 ∨ B.card=5
  triples : ∀ A : Finset X,A.card=3 → ∃! B,B∈D ∧ A⊆B
  pairs : ∀ (A : Finset X) (b : Bool),A.card=2 →
    ∃! B,B∈D ∧ A⊆B ∧ (B.card=3 ∨ B.card=4 ∧ c B=b)
  points : ∀ A : Finset X,A.card=1 → ∃! B,B∈D ∧ A⊆B ∧ B.card=3

omit [DecidableEq X] in
theorem single_tag (c : Finset X → Bool) (A : Finset X) (b : Bool) :
    {b}⊆poleTags c A ↔ A.card=3 ∨ A.card=4 ∧ c A=b := by
  by_cases h : A.card=3
  · simp [poleTags,h]
  · by_cases j : A.card=4 <;> simp [poleTags,h,j,eq_comm]

omit [DecidableEq X] in
theorem both_tags (c : Finset X → Bool) (B : Finset X) :
    univ⊆poleTags c B ↔ B.card=3 := by
  constructor
  · intro all
    have size := card_le_card all
    simp only [card_univ,Fintype.card_bool] at size
    by_contra ne
    by_cases j : B.card=4 <;> simp [poleTags,ne,j] at size
  · intro h
    simp only [poleTags,if_pos h,Subset.rfl]

theorem rows_iff_lift (D : Finset (Finset X)) (c : Finset X → Bool) :
    LabelledRows D c ↔ (lift D (poleTags c)).IsBlockDesign 3 5 := by
  rw [lift_iff]
  constructor
  · intro h
    constructor
    · intro B mem
      rcases h.sizes B mem with e|e|e <;> simp [poleTags,e]
    · intro A S size
      have bound := card_le_univ S
      simp only [Fintype.card_bool] at bound
      rcases (show S.card=0 ∨ S.card=1 ∨ S.card=2 by omega) with z|one|two
      · have e := card_eq_zero.mp z
        simpa [e] using h.triples A (by omega)
      · obtain ⟨b,rfl⟩ := card_eq_one.mp one
        simpa only [single_tag] using h.pairs A b (by simp_all)
      · have e : S=univ := eq_univ_of_card S (by simpa using two)
        simpa only [e,both_tags] using h.points A (by omega)
  · rintro ⟨size,rows⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro B mem
      have u := size B mem
      by_cases h : B.card=3
      · exact Or.inl h
      by_cases j : B.card=4
      · exact Or.inr (Or.inl j)
      simp [poleTags,h,j] at u
      exact Or.inr (Or.inr u)
    · intro A ha
      simpa using rows A ∅ (by simp [ha])
    · intro A b ha
      simpa only [single_tag] using rows A {b} (by simp [ha])
    · intro A ha
      simpa only [both_tags] using rows A univ (by simp [ha])

omit [DecidableEq X] in
theorem tag_colouring {D : Finset (Finset X)} {t : Finset X → Finset Bool}
    (size : ∀ B∈D,B.card+(t B).card=5) :
    ∃ c : Finset X → Bool,∀ B∈D,poleTags c B=t B := by
  let c (B : Finset X) := if h : ∃ b,t B={b} then h.choose else false
  refine ⟨c,fun B mem ↦ ?_⟩
  have u := size B mem
  have le := card_le_univ (t B)
  simp only [Fintype.card_bool] at le
  by_cases h : B.card=3
  · have e : t B=univ := eq_univ_of_card (t B) (by simp only [Fintype.card_bool];omega)
    simp [poleTags,h,e]
  by_cases j : B.card=4
  · have one := card_eq_one.mp (show (t B).card=1 by omega)
    simp only [poleTags,if_neg h,if_pos j,c,dif_pos one]
    exact one.choose_spec.symm
  · have z := card_eq_zero.mp (show (t B).card=0 by omega)
    simp [poleTags,h,j,z]

theorem design_iff_labelled_rows :
    (∃ H : Finset (Finset (X ⊕ Bool)),H.IsBlockDesign 3 5) ↔
      ∃ D : Finset (Finset X),∃ c : Finset X → Bool,LabelledRows D c := by
  constructor
  · rintro ⟨H,design⟩
    obtain ⟨t,h⟩ := recover_tags design
    have projected := (lift_iff _ _).mp (h.symm ▸ design)
    obtain ⟨c,hc⟩ := tag_colouring projected.1
    refine ⟨traces H,c,(rows_iff_lift _ _).mpr ?_⟩
    have eq : lift (traces H) (poleTags c)=lift (traces H) t :=
      image_congr fun B hb ↦ by rw [hc B hb]
    rwa [eq,h]
  · rintro ⟨D,c,rows⟩
    exact ⟨_,(rows_iff_lift _ _).mp rows⟩

#print axioms poleTags
#print axioms LabelledRows
#print axioms single_tag
#print axioms both_tags
#print axioms rows_iff_lift
#print axioms tag_colouring
#print axioms design_iff_labelled_rows
end
end Erdos722.FortyOneCompletion
