import Green51MaximumRootSize

/-! # Reading the two rows of every translate of the canonical root -/

open scoped Pointwise

namespace Green51OneHoleRoots
open Finset Green51BoundaryPairs Green51HyperplaneRoots Green51FibreGraphs
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem add_single_mem (x y : V) (C : Finset V) : y∈({x}:Finset V)+C ↔ x+y∈C := by
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp h
    obtain rfl := mem_singleton.mp ha
    simpa only [←add_assoc,ZModModule.add_self,zero_add] using hb
  · intro h
    exact mem_add.mpr ⟨x,mem_singleton_self _,x+y,h,by rw [←add_assoc,ZModModule.add_self,zero_add]⟩

theorem cancel_translation (x : V) (C : Finset V) : {x}+({x}+C)=C := by
  ext y
  rw [add_single_mem,add_single_mem,←add_assoc,ZModModule.add_self,zero_add]

theorem translated_rows (A : Finset (ZMod 2 × V)) (a b : ZMod 2) (x : V) :
    rows ({(a,x)}+A) b={x}+rows A (a+b) := by
  ext y
  simp only [rows,mem_filter,mem_univ,true_and,add_single_mem]
  rfl

theorem canonical_rows (B : Finset V) (a b : ZMod 2) (x : V) :
    rows ({(a,x)}+slab {0} B) b=if b=a then {x} else {x}+B := by
  rw [translated_rows,slab_rows]
  by_cases e : b=a
  · subst b
    simp [ZModModule.add_self]
  · have ne : a+b≠0 := fun h => e (add_left_cancel (h.trans (ZModModule.add_self a).symm))
    simp [e,ne]

theorem rows_ext {A T : Finset (ZMod 2 × V)} (h₀ : rows A 0=rows T 0) (h₁ : rows A 1=rows T 1) :
    A=T := by
  have eq : rows A=rows T := by
    funext b
    rcases (show ∀ b:ZMod 2, b=0 ∨ b=1 by decide) b with rfl|rfl <;> assumption
  rw [←pack_rows A,eq,pack_rows]

theorem singleton_parameter {B : Finset V} {A : Finset (ZMod 2 × V)}
    (cross : rows A 0+rows A 1=B) (one : (rows A 0).card=1 ∨ (rows A 1).card=1) :
    ∃ g : ZMod 2 × V, A={g}+slab {0} B := by
  rcases one with h|h
  · obtain ⟨x,hx⟩ := card_eq_one.mp h
    rw [hx] at cross
    refine ⟨(0,x),rows_ext ?_ ?_⟩
    · simpa only [canonical_rows,if_true] using hx
    · rw [canonical_rows,if_neg one_ne_zero,←cross,cancel_translation]
  · obtain ⟨x,hx⟩ := card_eq_one.mp h
    rw [hx,add_comm] at cross
    refine ⟨(1,x),rows_ext ?_ ?_⟩
    · rw [canonical_rows,if_neg zero_ne_one,←cross,cancel_translation]
    · simpa only [canonical_rows,if_true] using hx

end Green51OneHoleRoots

#print axioms Green51OneHoleRoots.add_single_mem
#print axioms Green51OneHoleRoots.cancel_translation
#print axioms Green51OneHoleRoots.translated_rows
#print axioms Green51OneHoleRoots.canonical_rows
#print axioms Green51OneHoleRoots.rows_ext
#print axioms Green51OneHoleRoots.singleton_parameter
