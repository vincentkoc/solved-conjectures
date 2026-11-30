import Green51SquareColorCounts
import Green51BinaryDirectionSquares

/-! # Removing two edge targets by translating the four vertex colours -/

open scoped Pointwise

open Finset
namespace Green51GraphDoubleCovariance
open scoped Classical
local notation "F" => ZMod 2
local notation "Z" => F×F
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

theorem all_binary {P : F→Prop} : (∀ z, P z) ↔ P 0 ∧ P 1 := by
  refine ⟨fun h => ⟨h 0,h 1⟩,?_⟩
  rintro ⟨h,j⟩ z
  fin_cases z <;> assumption

def corners : (Z→Y) ≃ (Σ _ : Y×Y, Y×Y) where
  toFun f := ⟨(f (0,0),f (1,1)),(f (1,0),f (0,1))⟩
  invFun h z := if z.1=0 then (if z.2=0 then h.1.1 else h.2.2)
    else (if z.2=0 then h.2.1 else h.1.2)
  left_inv f := by funext ⟨i,j⟩;fin_cases i <;> fin_cases j <;> rfl
  right_inv h := by obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := h;rfl

theorem proper_iff (f : Z→Y) : corners f∈proper_squares Y ↔
    ∀ z, f z≠f (z+(1,0)) ∧ f z≠f (z+(0,1)) := by
  have two : (1:F)+1=0 := rfl
  simp [proper_squares,neighbors,corners,Prod.forall,all_binary,Prod.mk_add_mk,two,ne_comm]
  aesop

variable [AddCommGroup Y] [Module F Y]

def gauge (L : Z→+Y) : (Z→Y) ≃ (Z→Y) where
  toFun f x := f x+L x
  invFun f x := f x-L x
  left_inv f := by funext x;simp
  right_inv f := by funext x;simp

theorem gauge_edge (L : Z→+Y) (f : Z→Y) (x z : Z) :
    gauge L f x≠gauge L f (x+z) ↔ f x+f (x+z)≠L z := by
  change ¬ _=_ ↔ ¬ _=_
  apply not_congr
  change f x+L x=f (x+z)+L (x+z) ↔ _
  rw [map_add,show f (x+z)+(L x+L z)=(f (x+z)+L z)+L x by abel,add_left_inj]
  constructor
  · intro h;rw [h]
    rw [add_right_comm,ZModModule.add_self,zero_add]
  · intro h
    calc
      f x = f (x+z)+(f x+f (x+z)) := by rw [add_left_comm,ZModModule.add_self,add_zero]
      _ = _ := by rw [h]

theorem shifted_square_count (u v : Y) :
    (univ.filter (fun f : Z→Y => ∀ z, f z+f (z+(1,0))≠u ∧ f z+f (z+(0,1))≠v)).card=
      (proper_squares Y).card := by
  classical
  let L := (direction_plane u v).toAddMonoidHom
  let E := (gauge L).trans corners
  have edge1 : L (1,0)=u := by change (1:F)•u+(0:F)•v=u;simp
  have edge2 : L (0,1)=v := by change (0:F)•u+(1:F)•v=v;simp
  have eq : (univ.filter (fun f : Z→Y => ∀ z, f z+f (z+(1,0))≠u ∧ f z+f (z+(0,1))≠v)).map E.toEmbedding=
      proper_squares Y := by
    ext w
    obtain ⟨f,rfl⟩ := E.surjective w
    rw [Finset.mem_map_equiv]
    simp only [Equiv.symm_apply_apply,mem_filter,mem_univ,true_and]
    change _ ↔ corners (gauge L f)∈proper_squares Y
    rw [proper_iff]
    simp only [gauge_edge,edge1,edge2]
  simpa only [card_map] using congrArg Finset.card eq

end Green51GraphDoubleCovariance

#print axioms Green51GraphDoubleCovariance.all_binary
#print axioms Green51GraphDoubleCovariance.corners
#print axioms Green51GraphDoubleCovariance.proper_iff
#print axioms Green51GraphDoubleCovariance.gauge
#print axioms Green51GraphDoubleCovariance.gauge_edge
#print axioms Green51GraphDoubleCovariance.shifted_square_count
