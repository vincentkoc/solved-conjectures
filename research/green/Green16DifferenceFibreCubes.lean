import Green16BinaryDigitCollisions

/-! # Counting triples of edges in each common difference class -/

namespace Green16DifferenceFibreCubes

open Finset Green16BinaryDigitCollisions

abbrev Edge (n : ℕ) := Word n × Word n
abbrev Triple (α : Type*) := α × (α × α)

def edges {n : ℕ} (C : Finset (Word n)) := C ×ˢ C
def shift {n : ℕ} (p : Edge n) := diff p.1 p.2
def cube {α : Type*} (S : Finset α) := S ×ˢ (S ×ˢ S)
def shifts {n : ℕ} (C : Finset (Word n)) := (edges C).image shift
def fibre {n : ℕ} (C : Finset (Word n)) (d : Fin n → ℤ) := (edges C).filter fun p => shift p=d

def repeated {α : Type*} (t : Triple α) : Prop := t.1=t.2.1 ∧ t.1=t.2.2

theorem cube_size {α : Type*} (S : Finset α) : (cube S).card=S.card^3 := by
  simp [cube]
  ring

theorem equal_edges {α : Type*} [DecidableEq α] (S : Finset α) :
    (cube S |>.filter (fun t => t.1=t.2.1 ∧ t.1=t.2.2)).card=S.card := by
  let f : α → Triple α := fun x => (x,x,x)
  have eq : (cube S).filter (fun t => t.1=t.2.1 ∧ t.1=t.2.2)=S.image f := by
    ext t
    constructor
    · intro h
      obtain ⟨h,l,r⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨t.1,(mem_product.mp h).1,by rcases t with ⟨a,b,c⟩; simp_all [f]⟩
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      simp [cube,f,hx]
  rw [eq,card_image_of_injective]
  exact fun x y h => congrArg Prod.fst h

theorem unequal_edges {α : Type*} [DecidableEq α] (S : Finset α) :
    ((cube S).filter (fun t => ¬(t.1=t.2.1 ∧ t.1=t.2.2))).card=S.card^3-S.card := by
  have h := card_filter_add_card_filter_not (s := cube S) (fun t => t.1=t.2.1 ∧ t.1=t.2.2)
  rw [equal_edges,cube_size] at h
  omega

theorem zero_size {n : ℕ} (C : Finset (Word n)) : (fibre C 0).card=C.card := by
  let f : Word n → Edge n := fun x => (x,x)
  have eq : fibre C 0=C.image f := by
    ext t
    constructor
    · intro ht
      obtain ⟨m,z⟩ := mem_filter.mp ht
      have e := (zero_iff t.1 t.2).mp z
      exact mem_image.mpr ⟨t.1,(mem_product.mp m).1,by rcases t with ⟨u,v⟩; simp_all [f]⟩
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩,(zero_iff x x).mpr rfl⟩
  rw [eq,card_image_of_injective]
  exact fun x y h => congrArg Prod.fst h

end Green16DifferenceFibreCubes

#print axioms Green16DifferenceFibreCubes.unequal_edges
