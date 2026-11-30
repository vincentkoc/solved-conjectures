import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic

/-! # Counting pointwise colorings with a prescribed marked set -/

open scoped Pointwise

open Finset
namespace Green51UniformSliceFlatLaw
open scoped Classical
variable {V Y : Type*} [Fintype V] [Fintype Y] [DecidableEq V] [DecidableEq Y]

def marked (c : Y) (f : V→Y) : Finset V := univ.filter fun v => f v=c

def forced (c : Y) (T : Finset V) : Finset (V→Y) :=
  Fintype.piFinset fun v => if v∈T then {c} else univ

theorem forced_card (c : Y) (T : Finset V) :
    (forced c T).card*(Fintype.card Y)^T.card=(Fintype.card Y)^(Fintype.card V) := by
  classical
  rw [forced,Fintype.card_piFinset]
  have a (v : V) : (if v∈T then ({c}:Finset Y) else univ).card=
      if v∈T then 1 else Fintype.card Y := by split_ifs <;> simp
  simp_rw [a]
  have b : (∏ v : V, if v∈T then 1 else Fintype.card Y)=(Fintype.card Y)^(Fintype.card V-T.card) := by
    have eqc : (univ.filter (fun v : V => v ∉ T)) = Tᶜ := by ext v; simp
    simp [Finset.prod_ite, eqc, Finset.card_compl]
  rw [b,←pow_add,Nat.sub_add_cancel (card_le_univ _)]

theorem exact_fiber_card (c : Y) (T : Finset V) :
    ((univ : Finset (V→Y)).filter fun f => marked c f=T).card=
      (Fintype.card Y-1)^(Fintype.card V-T.card) := by
  classical
  let P := fun v : V => if v∈T then ({c}:Finset Y) else univ.erase c
  have eq : (univ.filter fun f : V→Y => marked c f=T)=Fintype.piFinset P := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h v
      have mem (z : V) : z∈T ↔ f z=c := by rw [←h];simp [marked]
      by_cases hz : v∈T
      · simpa [P,hz] using (mem v).mp hz
      · simpa [P,hz] using (mem v).not.mp hz
    · intro good
      ext v
      have loc := good v
      by_cases hz : v∈T
      · have h : f v=c := by simpa [P,hz] using loc
        simp [marked,hz,h]
      · have h : f v≠c := by simpa [P,hz] using loc
        simp [marked,hz,h]
  rw [eq,Fintype.card_piFinset]
  have a (v : V) : (P v).card=if v∈T then 1 else Fintype.card Y-1 := by
    by_cases hz : v∈T <;> simp [P,hz]
  simp_rw [a]
  have eqc : (univ.filter (fun v : V => v ∉ T)) = Tᶜ := by ext v; simp
  simp [Finset.prod_ite, eqc, Finset.card_compl]

end Green51UniformSliceFlatLaw

#print axioms Green51UniformSliceFlatLaw.marked
#print axioms Green51UniformSliceFlatLaw.forced
#print axioms Green51UniformSliceFlatLaw.forced_card
#print axioms Green51UniformSliceFlatLaw.exact_fiber_card
