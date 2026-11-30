import Green51SparseMatchingCount

/-! # Counting sections of a map on a prescribed set of sums -/

open scoped Pointwise

open Finset
namespace Green51TypicalGraphDoubles
open scoped Classical
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

noncomputable def sections (C : Finset α) (g : α → β) (T : Finset β) :=
  C.powerset.filter fun P : Finset α => P.image g = T ∧ Set.InjOn g (P : Set α)

theorem section_bound (C : Finset α) (g : α → β) (T : Finset β) (B : ℕ)
    (size : ∀ y ∈ T, (C.filter (g · = y)).card ≤ B) : (sections C g T).card ≤ B^T.card := by
  classical
  let S := sections C g T
  have hit (P : ↥S) (y : ↥T) : ∃ w ∈ P.val, g w=y.val := by
    have h := (mem_filter.mp P.property).2.1
    exact mem_image.mp (h.symm ▸ y.property)
  let sel (P : ↥S) (y : ↥T) := Classical.choose (hit P y)
  have word (P : ↥S) (y : ↥T) : sel P y ∈ P.val ∧ g (sel P y)=y.val := Classical.choose_spec (hit P y)
  let enc (P : ↥S) (y : ↥T) : ↥(C.filter (g · = y.val)) :=
    ⟨sel P y,mem_filter.mpr ⟨(mem_powerset.mp (mem_filter.mp P.property).1) (word P y).1,(word P y).2⟩⟩
  have cover (P : ↥S) {v} (hv : v∈P.val) : ∃ y : ↥T, sel P y=v := by
    obtain ⟨eq,inj⟩ := (mem_filter.mp P.property).2
    let y : ↥T := ⟨g v,eq ▸ mem_image_of_mem g hv⟩
    exact ⟨y,inj (word P y).1 hv (word P y).2⟩
  have inj : Function.Injective enc := by
    intro P Q eq
    have same (y : ↥T) : sel P y=sel Q y := congrArg Subtype.val (congrFun eq y)
    apply Subtype.ext
    ext v
    constructor
    · intro h
      obtain ⟨y,rfl⟩ := cover P h
      exact same y ▸ (word Q y).1
    · intro h
      obtain ⟨y,rfl⟩ := cover Q h
      exact (same y).symm ▸ (word P y).1
  have bound := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_coe,Fintype.card_pi] at bound
  apply bound.trans
  calc
    _ ≤ ∏ _ : ↥T, B := prod_le_prod' (fun y _ => size y.val y.property)
    _ = _ := by simp

theorem labeled_count (C : Finset α) (g : α → β) (U : Finset β) (t B : ℕ)
    (size : ∀ y ∈ U, (C.filter (g · = y)).card ≤ B) :
    ((U.powersetCard t).biUnion (sections C g)).card ≤ U.card.choose t * B^t := by
  rw [←card_powersetCard t U]
  apply card_biUnion_le_card_mul
  intro T hT
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hT
  exact (section_bound C g T B (fun y hy => size y (sub hy))).trans_eq (by rw [sz])

end Green51TypicalGraphDoubles

#print axioms Green51TypicalGraphDoubles.sections
#print axioms Green51TypicalGraphDoubles.section_bound
#print axioms Green51TypicalGraphDoubles.labeled_count
