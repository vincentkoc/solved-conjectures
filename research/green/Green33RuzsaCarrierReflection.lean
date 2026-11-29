import Green33RuzsaDeletedRows

/-! Reflection about the center interchanges the two graph layers and preserves
both the number of holes and the number of outside labels. -/
namespace Green33RuzsaRows
open Finset
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def flip (t : G) (A : Finset G) := A.image (fun a => t-a)

@[simp] theorem mem_flip (t z : G) (A : Finset G) : z∈flip t A ↔ t-z∈A := by
  constructor
  · rintro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    simpa using ha
  · intro h
    exact mem_image.mpr ⟨t-z,h,by simp⟩

@[simp] theorem card_flip (t : G) (A : Finset G) : (flip t A).card=A.card :=
  card_image_of_injective _ (fun _ _ e => sub_right_inj.mp e)

private theorem flip_add (t : G) (A : Finset G) : flip t A+flip t A=flip (t+t) (A+A) := by
  ext z
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨r+s,add_mem_add hr hs,by abel⟩
  · intro h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    obtain ⟨r,hr,s,hs,rfl⟩ := mem_add.mp hc
    exact mem_add.mpr ⟨t-r,mem_image_of_mem _ hr,t-s,mem_image_of_mem _ hs,by abel⟩

theorem holes_flip [Fintype G] (t : G) (A : Finset G) :
    (univ\(flip t A+flip t A)).card=(univ\(A+A)).card := by
  rw [flip_add]
  have eq : univ\flip (t+t) (A+A)=flip (t+t) (univ\(A+A)) := by ext;simp
  rw [eq,card_flip]

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

private theorem flip_base (w : Fˣ) (v : F) : flip (center w v) (base F)=reflected w v := by
  unfold flip base reflected
  rw [image_image]
  rfl

private theorem mem_base_swap (w : Fˣ) (v : F) (z : Space F) :
    z∈reflected w v ↔ center w v-z∈base F := by rw [←flip_base,mem_flip]

private theorem mem_carrier_swap (w : Fˣ) (v : F) (z : Space F) :
    center w v-z∈carrier w v ↔ z∈carrier w v := by
  simp only [carrier,mem_union,mem_base_swap,sub_sub_cancel]
  tauto

theorem outside_flip (w : Fˣ) (v : F) (A : Finset (Space F)) :
    (flip (center w v) A\carrier w v).card=(A\carrier w v).card := by
  have e : flip (center w v) A\carrier w v=flip (center w v) (A\carrier w v) := by
    ext z
    simp only [mem_flip,mem_sdiff,mem_carrier_swap]
  rw [e,card_flip]

theorem inside_flip (w : Fˣ) (v : F) (A : Finset (Space F)) :
    (flip (center w v) A∩base F).card=(A∩reflected w v).card := by
  have e : flip (center w v) A∩base F=flip (center w v) (A∩reflected w v) := by
    ext z
    simp only [mem_flip,mem_inter,mem_base_swap,sub_sub_cancel]
  rw [e,card_flip]

#print axioms mem_flip
#print axioms card_flip
#print axioms holes_flip
#print axioms outside_flip
#print axioms inside_flip
end Green33RuzsaRows
