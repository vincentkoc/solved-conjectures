import Erdos722LatinCosetSystems

/-! # Local Latin graphs distinguish translations differing at one coordinate -/
namespace Erdos722.PathTransport
open Equiv FourPoint LatinFillings
open scoped Classical
noncomputable section

abbrev Assignment := Symbol → Fibre

def accepts (q : Quasigroup) (x : Assignment) : Prop := graph q (fun j => symbols (x j))

def fixedBy (t : Assignment) (q : Quasigroup) : Prop := ∀ x, accepts q x → accepts q (x+t)

theorem accepted_exists (q : Quasigroup) : ∃ x, accepts q x := by
  let v : Symbol → Symbol := ![0,0,0,q.val 0 0 0]
  exact ⟨fun j => symbols.symm (v j),by simp only [accepts,Equiv.apply_symm_apply]; rfl⟩

theorem coordinate_unique (q : Quasigroup) (i : Symbol) {x y : Assignment}
    (hx : accepts q x) (hy : accepts q y) (same : ∀ j, j≠i → x j=y j) : x i=y i := by
  let v : Symbol → Symbol := fun j => symbols (x j)
  obtain ⟨w,_,unique⟩ := graph_complete q i v
  have xg : graph q (Function.update v i (symbols (x i))) := by
    change graph q (Function.update v i (v i))
    rw [Function.update_eq_self]
    exact hx
  have yr : Function.update v i (symbols (y i))=(fun j => symbols (y j)) := by
    funext j
    by_cases h : j=i
    · subst j; rw [Function.update_self]
    · rw [Function.update_of_ne h];exact congrArg symbols (same j h)
  apply symbols.injective
  have yg : graph q (Function.update v i (symbols (y i))) := by rw [yr]; exact hy
  exact (unique _ xg).trans (unique _ yg).symm

theorem fixed_direction_unique (q : Quasigroup) (i : Symbol) {t u : Assignment}
    (ht : fixedBy t q) (hu : fixedBy u q) (same : ∀ j, j≠i → t j=u j) : t i=u i := by
  obtain ⟨x,hx⟩ := accepted_exists q
  have e := coordinate_unique q i (ht x hx) (hu x hx) (fun j h => congrArg (x j+·) (same j h))
  exact add_left_cancel e

def rotateFibre (s : Colour) : Perm Fibre where
  toFun := move s
  invFun := move s⁻¹
  left_inv := move_inv s
  right_inv x := by simpa only [inv_inv] using move_inv s⁻¹ x

def relabelFrame (c : Symbol → Colour) (q : Quasigroup) :=
  relabel q (fun j => symbols.permCongr (rotateFibre (c j)))

theorem accepts_frame (c : Symbol → Colour) (q : Quasigroup) (x : Assignment) :
    accepts (relabelFrame c q) (fun j => move (c j) (x j)) ↔ accepts q x := by
  simpa only [accepts,relabelFrame,Equiv.permCongr_apply,Equiv.symm_apply_apply,rotateFibre,
    Equiv.coe_fn_mk] using graph_relabel q (fun j => symbols.permCongr (rotateFibre (c j))) (fun j => symbols (x j))

theorem frame_injective (c : Symbol → Colour) : Function.Injective (relabelFrame c) := by
  intro p q eq
  apply graph_recovers
  intro x
  let y (j : Symbol) := symbols.symm (x j)
  have h := (accepts_frame c p y).symm.trans (eq ▸ accepts_frame c q y)
  simpa only [accepts,y,Equiv.apply_symm_apply] using h

theorem rotated_fixed (c : Symbol → Colour) {t : Assignment} {q : Quasigroup} (h : fixedBy t q) :
    fixedBy (fun j => move (c j) (t j)) (relabelFrame c q) := by
  intro x hx
  let y (j : Symbol) := move (c j)⁻¹ (x j)
  have back (j : Symbol) : move (c j) (y j)=x j := (rotateFibre (c j)).apply_symm_apply (x j)
  have hx' : accepts q y := (accepts_frame c q y).mp (by simpa only [back] using hx)
  have endp := (accepts_frame c q (y+t)).mpr (h y hx')
  change accepts (relabelFrame c q) (fun j => x j+move (c j) (t j))
  simpa only [Pi.add_apply,move_add,back] using endp

#print axioms Assignment
#print axioms accepts
#print axioms fixedBy
#print axioms accepted_exists
#print axioms coordinate_unique
#print axioms fixed_direction_unique
#print axioms rotateFibre
#print axioms relabelFrame
#print axioms accepts_frame
#print axioms frame_injective
#print axioms rotated_fixed
end
end Erdos722.PathTransport
