import Erdos722FullPointMotionCount
import Erdos722JointZeroSites

/-! # Fixed points of the unique translation on the canonical Steiner carrier -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

def pointShift {d : ℕ} (t : Cube d → Fibre) : Perm (Fin (4*2^d)) :=
  (fourLabels d).permCongr (pointForm 1 1 t)

private theorem raw_fixed {d : ℕ} (t : Cube d → Fibre) (x : Cube d × Fibre) :
    pointForm (1 : Perm (Cube d)) 1 t x=x ↔ t x.1=0 := by
  obtain ⟨i,z⟩ := x
  change (i,move 1 z+t i)=(i,z) ↔ t i=0
  rw [move_one]
  constructor
  · intro h
    exact add_left_cancel ((congrArg Prod.snd h).trans (add_zero z).symm)
  · intro h;rw [h,add_zero]

theorem point_shift_fixed {d : ℕ} (t : Cube d → Fibre) :
    (univ.filter (fun x => pointShift t x=x)).card=4*(zeroSites t).card := by
  let e := fourLabels d
  let raw := pointForm (1 : Perm (Cube d)) 1 t
  have mapped : ((zeroSites t) ×ˢ (univ : Finset Fibre)).map e.toEmbedding=
      univ.filter (fun x => pointShift t x=x) := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    simp only [mem_map_equiv,mem_product,mem_univ,and_true,mem_filter,true_and,Equiv.symm_apply_apply]
    rw [mem_zero_sites]
    change t y.1=0 ↔ e (raw (e.symm (e y)))=e y
    rw [e.symm_apply_apply,e.injective.eq_iff]
    exact (raw_fixed t y).symm
  rw [←mapped,card_map,card_product,card_univ]
  have four : Fintype.card Fibre=4 := by decide
  rw [four,mul_comm]

theorem point_shift_involutive {d : ℕ} (t : Cube d → Fibre) : Function.Involutive (pointShift t) := by
  intro x
  obtain ⟨⟨i,z⟩,rfl⟩ := (fourLabels d).surjective x
  simp only [pointShift,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  apply (fourLabels d).injective.eq_iff.mpr
  change (i,move 1 (move 1 z+t i)+t i)=(i,z)
  rw [move_one,move_one,add_assoc,fibre_double,add_zero]

theorem point_shift_mem {d : ℕ} (hd : 3≤d) {a : AllFillings d} {t : Cube d → Fibre}
    (pres : Preserves (pathArray d hd) t a) : pointShift t∈automorphisms (design d hd a) :=
  ((automorphismRelabel (fourLabels d) (system d hd a).blocks) ⟨_,pres⟩).prop

theorem point_shift_ne_one {d : ℕ} {t : Cube d → Fibre} (ne : t≠0) : pointShift t≠1 := by
  intro eq
  apply ne
  funext i
  have h := Equiv.congr_fun eq (fourLabels d (i,0))
  change fourLabels d (pointForm 1 1 t ((fourLabels d).symm (fourLabels d (i,0))))=fourLabels d (i,0) at h
  rw [Equiv.symm_apply_apply] at h
  exact (raw_fixed t (i,0)).mp ((fourLabels d).injective h)

#print axioms pointShift
#print axioms point_shift_fixed
#print axioms point_shift_involutive
#print axioms point_shift_mem
#print axioms point_shift_ne_one
end
end Erdos722.PathTransport
