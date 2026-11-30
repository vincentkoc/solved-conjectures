import Mathlib

/-! # Cartesian products for a list of independently chosen finite sets -/

open Finset
open scoped Classical Pointwise

namespace Green39FiniteTestLists

variable {G : Type*}

private def prepend : G × List G ↪ List G where
  toFun e := e.1 :: e.2
  inj' := by rintro ⟨a,l⟩ ⟨b,m⟩ h;simpa using h

def box : List (Finset G) → Finset (List G)
  | [] => {[]}
  | S::Ss => (S ×ˢ box Ss).map prepend

@[simp] theorem cons_mem {x : G} {xs : List G} {S : Finset G} {Ss : List (Finset G)} :
    x::xs ∈ box (S::Ss) ↔ x∈S ∧ xs∈box Ss := by
  constructor
  · intro h
    obtain ⟨⟨a,l⟩,hm,eq⟩ := mem_map.mp h
    change a::l=x::xs at eq
    cases eq
    exact mem_product.mp hm
  · rintro ⟨hx,hl⟩
    exact mem_map.mpr ⟨(x,xs),mem_product.mpr ⟨hx,hl⟩,rfl⟩

theorem box_subset {Us Ss : List (Finset G)} (sub : List.Forall₂ (· ⊆ ·) Us Ss) :
    box Us ⊆ box Ss := by
  induction sub with
  | nil => rfl
  | cons inside _ ih => exact map_subset_map.mpr (product_subset_product inside ih)

theorem box_size (Ss : List (Finset G)) : (box Ss).card=(Ss.map card).prod := by
  induction Ss with
  | nil => simp [box]
  | cons S Ss ih => simp [box,ih]

theorem uniform_size (Ss : List (Finset G)) (s : ℕ) (all : ∀ S∈Ss,S.card=s) :
    (box Ss).card=s^Ss.length := by
  induction Ss with
  | nil => simp [box]
  | cons S Ss ih =>
    simp [box,all S (by simp),ih (fun U h => all U (by simp [h])),pow_succ,mul_comm]

theorem filter_cons (U : Finset G) (Us : List (Finset G)) (P : List G → Prop) [DecidablePred P] :
    ((box (U::Us)).filter P).card =
      ∑ x∈U,((box Us).filter fun l => P (x::l)).card := by
  classical
  simp only [box,card_filter,sum_map,sum_product]
  rfl

theorem sum_mem [AddCommGroup G] [DecidableEq G] {Ss : List (Finset G)} {l : List G} (h : l∈box Ss) :
    l.sum∈Ss.sum := by
  induction Ss generalizing l with
  | nil =>
    have eq : l=[] := by simpa [box] using h
    simp [eq]
  | cons S Ss ih =>
    obtain ⟨⟨x,l'⟩,hm,rfl⟩ := mem_map.mp h
    obtain ⟨hx,hl⟩ := mem_product.mp hm
    change x+l'.sum∈S+Ss.sum
    exact mem_add.mpr ⟨x,hx,l'.sum,ih hl,rfl⟩

#print axioms box_subset
#print axioms box_size
#print axioms uniform_size
#print axioms filter_cons
#print axioms sum_mem

end Green39FiniteTestLists
