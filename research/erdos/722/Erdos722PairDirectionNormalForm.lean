import Erdos722LatinFixedDirections

/-! # Normal forms for two simultaneous translation symmetries of a Latin cube -/
namespace Erdos722.FourSymbolTranslations
open Equiv LatinFillings
open scoped Classical
noncomputable section

/-- Cubes admitting both prescribed translations, in a fixed coordinate order. -/
def jointFixed (u v : Word) := {q : Quasigroup // ShiftFixed u q ∧ ShiftFixed v q}

theorem joint_fixed_congr (f : S → Perm S) (u v : Word) :
    Nat.card (jointFixed (wordDirections f u) (wordDirections f v))=Nat.card (jointFixed u v) := by
  symm
  apply Nat.card_congr
  exact (relabelEquiv f).subtypeEquiv fun q =>
    and_congr (relabel_fixed_iff f u q).symm (relabel_fixed_iff f v q).symm

/-- The symbol group is transitive on ordered bases of the two-dimensional binary fibre. -/
theorem normalize_pair {a b : S} (ha : a≠0) (hb : b≠0) (ne : a≠b) :
    ∃ f : Perm S, directions f a=2 ∧ directions f b=1 := by
  let f := Equiv.swap a (2:S)
  have zero : f 0=0 := Equiv.swap_apply_of_ne_of_ne ha.symm (by decide)
  have first : f a=2 := Equiv.swap_apply_left ..
  have nz : f b≠0 := fun h => hb (f.injective (h.trans zero.symm))
  have nt : f b≠2 := fun h => ne (f.injective (first.trans h.symm))
  let g := Equiv.swap (f b) (1:S)
  have z : g 0=0 := Equiv.swap_apply_of_ne_of_ne nz.symm (by decide)
  have t : g 2=2 := Equiv.swap_apply_of_ne_of_ne nt.symm (by decide)
  have one : g (f b)=1 := Equiv.swap_apply_left ..
  refine ⟨f.trans g,?_,?_⟩
  · change (g (f a) ^^^ g (f 0))=2
    rw [first,zero,z,t]; decide
  · change (g (f b) ^^^ g (f 0))=1
    rw [one,zero,z]; decide

/-- The same two-coordinate directions can be put into a fixed basis at each moving site. -/
theorem normalize_supported_pair (u v : Word) (same : ∀ j, u j=0 ↔ v j=0)
    (indep : ∀ j, u j≠0 → u j≠v j) :
    Nat.card (jointFixed u v)=Nat.card (jointFixed
      (fun j => if u j=0 then 0 else 2) (fun j => if u j=0 then 0 else 1)) := by
  have loc (j : S) : ∃ f : Perm S,
      directions f (u j)=(if u j=0 then 0 else 2) ∧ directions f (v j)=(if u j=0 then 0 else 1) := by
    by_cases z : u j=0
    · refine ⟨Equiv.refl _,?_⟩
      simp only [z,(same j).mp z,if_true,directions_zero,and_self]
    · simpa only [if_neg z] using normalize_pair z (fun eq => z ((same j).mpr eq)) (indep j z)
  choose f hf using loc
  have a : wordDirections f u=(fun j => if u j=0 then 0 else 2) := funext fun j => (hf j).1
  have b : wordDirections f v=(fun j => if u j=0 then 0 else 1) := funext fun j => (hf j).2
  rw [←a,←b,joint_fixed_congr]

#print axioms jointFixed
#print axioms joint_fixed_congr
#print axioms normalize_pair
#print axioms normalize_supported_pair
end
end Erdos722.FourSymbolTranslations
