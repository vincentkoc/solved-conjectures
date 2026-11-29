import Erdos722SixQuotientPresentations

/-! # Ordered pairs of nonzero distinct characters enumerate plane quotients -/
namespace Erdos722.IndexFourMotions
open Equiv Finset FourPoint MaximalMotions IndexTwoMotions
open scoped Classical
noncomputable section
variable {d : ℕ}

def masks (d : ℕ) := ((univ : Finset (Datum d)).erase 0).offDiag

theorem masks_spec (m : Datum d × Datum d) : m∈masks d ↔ m.1≠0 ∧ m.2≠0 ∧ m.1≠m.2 := by
  simp [masks,mem_offDiag]

def twoForms (m : Datum d × Datum d) := (form m.1).prod (form m.2)

def encode (L : Datum d →+ Fibre) : Datum d × Datum d :=
  (mask ((AddMonoidHom.fst _ _).comp L),mask ((AddMonoidHom.snd _ _).comp L))

theorem encode_forms (m : Datum d × Datum d) : encode (twoForms m)=m := by
  change (mask (form m.1), mask (form m.2))=m
  rw [mask_form,mask_form]

theorem forms_encode (L : Datum d →+ Fibre) : twoForms (encode L)=L := by
  simp only [twoForms,encode,form_mask]
  rfl

theorem forms_onto (m : Datum d × Datum d) : Function.Surjective (twoForms m) ↔ m∈masks d := by
  rw [masks_spec]
  let F := twoForms m
  constructor
  · intro onto
    obtain ⟨a,h⟩ := onto (1,0)
    obtain ⟨b,k⟩ := onto (0,1)
    have x : form m.1 a=1 := congrArg Prod.fst h
    have y : form m.2 b=1 := congrArg Prod.snd k
    have z : form m.2 a=0 := congrArg Prod.snd h
    refine ⟨fun hz => ?_,fun hz => ?_,fun hz => ?_⟩
    · simp [hz,form,dot] at x
    · simp [hz,form,dot] at y
    · rw [hz,z] at x;exact zero_ne_one x
  · rintro ⟨hn,kn,ne⟩
    obtain ⟨a,ha⟩ := form_active hn
    obtain ⟨b,hb⟩ := form_active kn
    by_contra miss
    change ¬∀ y,∃ x,F x=y at miss
    push Not at miss
    obtain ⟨z,hz⟩ := miss
    have bad : z∉F.range := fun ⟨x,h⟩ => hz x h
    have active : F a≠0 := fun h => ha (congrArg Prod.fst h)
    have line (x : Datum d) : F x=0 ∨ F x=F a :=
      (plane_line F.range active ⟨a,rfl⟩ bad _).mp ⟨x,rfl⟩
    have fb : (F a).2≠0 := by
      rcases line b with h|h
      · exact (hb (congrArg Prod.snd h)).elim
      · exact fun n => hb ((congrArg Prod.snd h).trans n)
    have equal : (F a).1=(F a).2 :=
      (by decide : ∀ s t : ZMod 2,s≠0 → t≠0 → s=t) _ _ ha fb
    apply ne (same_kernel ?_)
    intro x
    rcases line x with h|h
    · have eq : form m.1 x=form m.2 x := (congrArg Prod.fst h).trans (congrArg Prod.snd h).symm
      rw [eq]
    · have eq : form m.1 x=form m.2 x := (congrArg Prod.fst h).trans (equal.trans (congrArg Prod.snd h).symm)
      rw [eq]

theorem masks_card (d : ℕ) : (masks d).card=(4^(d+1)-1)*(4^(d+1)-2) := by
  simp only [masks,offDiag_card,card_erase_of_mem (mem_univ _),card_univ]
  have size : Fintype.card (Datum d)=4^(d+1) := by simp [Datum,Fibre]
  rw [size,←Nat.mul_sub_one]
  congr 1

#print axioms forms_onto
#print axioms masks_card
end
end Erdos722.IndexFourMotions
