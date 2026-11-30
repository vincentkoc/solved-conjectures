import Mathlib

/-! # Counting compatible words for a forest of pair constraints -/

open scoped Pointwise

open Finset
namespace Green51RectangularGraphFlats
open scoped Classical
variable {A Y : Type*} [Fintype A] [DecidableEq A] [Fintype Y] [AddCommGroup Y] [DecidableEq Y]

def ends : List (A×A×Y) → Finset A
  | [] => ∅
  | p::ps => insert p.1 (insert p.2.1 (ends ps))

def holds (p : A×A×Y) (f : A→Y) : Prop := f p.1+f p.2.1=p.2.2

def fresh : List (A×A×Y) → Prop
  | [] => True
  | p::ps => p.1≠p.2.1 ∧ p.1∉ends ps ∧ fresh ps

noncomputable def equations (ps : List (A×A×Y)) : Finset (A→Y) := univ.filter fun f => ∀ p∈ps, holds p f

private theorem endpoint_mem {ps : List (A×A×Y)} {p} (h : p∈ps) : p.1∈ends ps ∧ p.2.1∈ends ps := by
  induction ps with
  | nil => simp at h
  | cons a ps ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp [ends]
    · exact ⟨mem_insert_of_mem (mem_insert_of_mem (ih h).1),mem_insert_of_mem (mem_insert_of_mem (ih h).2)⟩

private theorem erase_input {ps : List (A×A×Y)} {x : A} (no : x∉ends ps) (f : A→Y) (y : Y) :
    Function.update f x y∈equations ps ↔ f∈equations ps := by
  simp only [equations,mem_filter,mem_univ,true_and]
  have eq (p) (hp : p∈ps) : holds p (Function.update f x y) ↔ holds p f := by
    have a : p.1≠x := fun h => no (h ▸ (endpoint_mem hp).1)
    have b : p.2.1≠x := fun h => no (h ▸ (endpoint_mem hp).2)
    simp [holds,Function.update_of_ne a,Function.update_of_ne b]
  exact ⟨fun h p hp => (eq p hp).mp (h p hp),fun h p hp => (eq p hp).mpr (h p hp)⟩

theorem fresh_card (ps : List (A×A×Y)) (hf : fresh ps) :
    (equations ps).card*Fintype.card Y^ps.length=Fintype.card Y^Fintype.card A := by
  classical
  induction ps with
  | nil => simp [equations,Fintype.card_fun]
  | cons p ps ih =>
    obtain ⟨neq,no,rest⟩ := hf
    have tail := ih rest
    let canon := fun f : A→Y => Function.update f p.1 (p.2.2-f p.2.1)
    have fixed (f : A→Y) : holds p (canon f) := by simp [canon,holds,neq.symm]
    have equiv : (↥(equations (p::ps)) × Y) ≃ ↥(equations ps) :=
      { toFun := fun ⟨f,y⟩ => ⟨Function.update f.val p.1 y,(erase_input no _ _).mpr
            (mem_filter.mpr ⟨mem_univ _,fun a ha => (mem_filter.mp f.property).2 a (List.mem_cons_of_mem _ ha)⟩)⟩
        invFun := fun f => ⟨⟨canon f.val,mem_filter.mpr ⟨mem_univ _,fun a ha => (List.mem_cons.mp ha).elim
            (fun h => h ▸ fixed f.val) (fun h => (mem_filter.mp ((erase_input no _ _).mpr f.property)).2 a h)⟩⟩,f.val p.1⟩
        left_inv := by
          rintro ⟨f,y⟩
          apply Prod.ext
          · apply Subtype.ext
            funext x
            have h := (mem_filter.mp f.property).2 p (List.mem_cons_self ..)
            change f.val p.1+f.val p.2.1=p.2.2 at h
            by_cases hx : x=p.1
            · subst x;simp [canon,neq.symm,←h]
            · simp [canon,hx]
          · simp
        right_inv := by
          intro f
          apply Subtype.ext
          funext x
          by_cases hx : x=p.1 <;> simp [canon,hx] }
    have sizes : (equations (p::ps)).card*Fintype.card Y=(equations ps).card := by simpa using Fintype.card_congr equiv
    rw [List.length_cons,pow_succ]
    nlinarith only [congrArg (· *Fintype.card Y^ps.length) sizes,tail]

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.ends
#print axioms Green51RectangularGraphFlats.holds
#print axioms Green51RectangularGraphFlats.fresh
#print axioms Green51RectangularGraphFlats.equations
#print axioms Green51RectangularGraphFlats.fresh_card
