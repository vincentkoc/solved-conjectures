import Erdos722MaximalPointGroupGauge
import Erdos722ExactFixedProduct

/-! # The change of the full point group under transversal block edits -/
namespace Erdos722.RigidityDistance
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def changed (a b : AllFillings d) : Finset (cubeRule d).blocks := univ.filter fun B => a B≠b B

theorem mem_changed {a b : AllFillings d} {B : (cubeRule d).blocks} : B∈changed a b ↔ a B≠b B := by
  simp [changed]

/-- On each edited block, the shifts of any three sites determine the last shift. -/
def observe (hd : 3≤d) (a : AllFillings d) (S : Finset (cubeRule d).blocks) :
    motionGroup hd a →+ (S → Fin 3 → Fibre) where
  toFun t B j := localShift t.val B.val j.castSucc
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem fixed_zero (q : Quasigroup) : fixedBy 0 q := by
  intro v hv
  simpa only [add_zero] using hv

private theorem local_zero (q : Quasigroup) {t : Assignment} (pres : fixedBy t q)
    (h : ∀ j : Fin 3, t j.castSucc=0) : t=0 := by
  have away (j : Fin 4) (hj : j≠3) : t j=(0:Assignment) j := by
    fin_cases j <;> first | exact h 0 | exact h 1 | exact h 2 | contradiction
  funext j
  by_cases hj : j=3
  · subst j
    exact fixed_direction_unique q 3 pres (fixed_zero q) away
  · exact away j hj

theorem kernel_preserves {hd : 3≤d} {a b : AllFillings d} {t : motionGroup hd a}
    (zero : t∈(observe hd a (changed a b)).ker) : t.val∈motionGroup hd b := by
  have pres := (preserves_iff_local ..).mp ((mem_motionGroup ..).mp t.prop)
  apply (mem_motionGroup ..).mpr
  apply (preserves_iff_local ..).mpr
  intro B
  by_cases ch : B∈changed a b
  · have h : localShift t.val B=0 := local_zero (a B) (pres B)
      (fun j => congrFun (congrFun (show observe hd a (changed a b) t=0 from zero) ⟨B,ch⟩) j)
    rw [h]
    exact fixed_zero _
  · have same : a B=b B := not_not.mp (fun ne => ch (mem_changed.mpr ne))
    rw [←same]
    exact pres B

/-- This compares arbitrary pairs of fixed-path fillings, with no assumption
on the pattern or type of the replaced cubes. -/
theorem group_order_edit_bound (hd : 3≤d) (a b : AllFillings d) :
    Nat.card (automorphisms (design d hd a))≤64^(changed a b).card*Nat.card (automorphisms (design d hd b)) := by
  let S := changed a b
  let f := observe hd a S
  let embed (t : f.ker) : motionGroup hd b := ⟨t.val.val,kernel_preserves t.prop⟩
  have inj : Function.Injective embed := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : motionGroup hd b => z.val) h
  have ker := Nat.card_le_card_of_injective embed inj
  have range := Nat.card_le_card_of_injective (fun x : f.range => x.val) Subtype.val_injective
  have size : Nat.card (S → Fin 3 → Fibre)=64^S.card := by
    rw [Nat.card_fun,Nat.card_fun,Nat.card_eq_fintype_card (α:=Fin 3),
      Nat.card_eq_fintype_card (α:=S),Fintype.card_coe]
    norm_num [Fibre,Nat.card_prod]
  have product := f.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv] at product
  rw [←motion_group_order,←motion_group_order,product]
  exact Nat.mul_le_mul (range.trans_eq size) ker

#print axioms kernel_preserves
#print axioms group_order_edit_bound
end
end Erdos722.RigidityDistance
