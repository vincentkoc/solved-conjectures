import Erdos722IncidentCharacterPlacement
import Erdos722EditKernelPointGroups

/-! # Two incident table edits realize every independent pair of simple equations -/
namespace Erdos722.EditRadius
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions RigidityDistance PlaneSpectrum
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem incident_exterior (hd : 3≤d) (B C : Block d) (b : (0 : Cube d)∈B.val) (c : (0 : Cube d)∈C.val) :
    ∃ o : Cube d,o∉B.val ∧ o∉C.val := by
  have four (D : Block d) : D.val.card=4 := (((cubeRule d).mem_blocks D.val).mp D.property).1
  have non : (B.val∩C.val).Nonempty := ⟨0,mem_inter.mpr ⟨b,c⟩⟩
  have E := card_union_add_card_inter B.val C.val
  have size := card_pos.mpr non
  rw [four,four] at E
  have large : 8≤(univ : Finset (Cube d)).card := by simpa [Cube] using Nat.pow_le_pow_right (by decide : 0<2) hd
  by_contra! all
  have eq : B.val∪C.val=univ := eq_univ_of_forall (fun i => mem_union.mpr (or_iff_not_imp_left.mpr (all i)))
  rw [eq] at E
  omega

theorem two_tables (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) {m n : Datum d}
    (mn : (m,n)∈masks d) (sm : Simple m) (sn : Simple n) :
    ∃ b : AllFillings d,(changed (cosets g u) b).card≤2 ∧ automorphisms (design d hd b)=jointCut g (twoForms (m,n)) := by
  obtain ⟨m0,n0,_⟩ := (masks_spec _).mp mn
  obtain ⟨x,sx⟩ := simple_at_site hd g u m0 sm
  obtain ⟨y,sy⟩ := simple_at_site hd g u n0 sn
  obtain ⟨B,z,hx,_⟩ := origin_block hd x x
  obtain ⟨t,off⟩ := exterior hd B
  obtain ⟨C,w,hy,ht⟩ := origin_block hd y t
  have ne : C≠B := fun eq => off (eq ▸ ht)
  obtain ⟨o,outB,outC⟩ := incident_exterior hd B C z w
  obtain ⟨ψ,⟨a,na,wa⟩,eψ⟩ := sx B z hx
  obtain ⟨χ,⟨e,ne',we⟩,eχ⟩ := sy C w hy
  obtain ⟨q,qeq⟩ := realize_character na ψ wa
  obtain ⟨r,req⟩ := realize_character ne' χ we
  let f (i : Block d) := if i=B then q else r
  obtain ⟨b,h,k⟩ := edit_kernel_group hd g u {B,C} o (by simp [outB,outC]) f (twoForms (m,n)) (by
    intro v
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,f,if_true,if_neg ne,qeq,req]
    change (ψ.comp (restriction B)) v=0 ∧ (χ.comp (restriction C)) v=0 ↔ (form m v,form n v)=(0,0)
    rw [eψ,eχ,Prod.mk.injEq])
  exact ⟨b,by simpa [card_pair ne.symm] using h,k⟩

#print axioms incident_exterior
#print axioms two_tables
end
end Erdos722.EditRadius
