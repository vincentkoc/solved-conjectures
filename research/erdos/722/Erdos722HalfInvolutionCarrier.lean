import Erdos722SymmetricClassSandwich
import Erdos722InvolutionFixedPoints

/-! # Recognizing the unique involution on the canonical point set -/
namespace Erdos722.PathTransport
open Finset Equiv QuadCompletion QuadSwitch FourPoint
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

/-- An intrinsic condition on the blocks and all point permutations. -/
def HalfInvolution {v : ℕ} (D : Finset (Finset (Fin v))) : Prop :=
  Nat.card (automorphisms D)=2 ∧ ∃ e : Perm (Fin v), e∈automorphisms D ∧ e≠1 ∧
    Function.Involutive e ∧ 2*(univ.filter (fun x => e x=x)).card=v

private theorem only_nonidentity {G : Type*} [Group G] [Finite G] (two : Nat.card G=2)
    {a b : G} (ha : a≠1) (hb : b≠1) : a=b := by
  classical
  let : Fintype G := Fintype.ofFinite _
  let S := (univ : Finset G).erase 1
  have size : S.card=1 := by
    rw [show S=univ.erase 1 from rfl,card_erase_of_mem (mem_univ _),card_univ,←Nat.card_eq_fintype_card,two]
  obtain ⟨y,eq⟩ := card_eq_one.mp size
  have elem (g : G) (ne : g≠1) : g=y := by
    have h : g∈S := mem_erase.mpr ⟨ne,mem_univ _⟩
    rw [eq,mem_singleton] at h
    exact h
  exact (elem a ha).trans (elem b hb).symm

theorem half_involution_iff {q : ℕ} (hq : 2≤q) (a : AllFillings (q+1)) :
    HalfInvolution (design (q+1) (by omega) a) ↔
      SinglePlane q (motions (pathArray (q+1) (by omega)) a) := by
  let d := q+1
  let hd : 3≤d := by dsimp [d];omega
  let M := pathArray d hd
  let D := design d hd a
  let S := motions M a
  have order : Nat.card (automorphisms D)=S.card+1 := point_group_motions hd a
  by_cases count : S.card=1
  · have two : Nat.card (automorphisms D)=2 := by omega
    obtain ⟨t,one⟩ := card_eq_one.mp count
    have mem : t∈S := one ▸ mem_singleton_self t
    obtain ⟨nt,pt⟩ := (mem_filter.mp mem).2
    have mu : pointShift t∈automorphisms D := point_shift_mem hd pt
    have nu := point_shift_ne_one nt
    have single : SinglePlane q S ↔ (zeroSites t).card=2^q := by
      change S.card=1 ∧ offDegree q S=0 ↔ _
      by_cases h : (zeroSites t).card=2^q <;> simp [one,offDegree,h]
    change HalfInvolution D ↔ SinglePlane q S
    rw [single]
    constructor
    · rintro ⟨_,e,he,ne,_,fixed⟩
      have eq : (⟨e,he⟩ : automorphisms D)=⟨pointShift t,mu⟩ := only_nonidentity two
        (fun h => ne (congrArg Subtype.val h)) (fun h => nu (congrArg Subtype.val h))
      have ep : e=pointShift t := congrArg Subtype.val eq
      rw [ep,point_shift_fixed] at fixed
      change 2*(4*(zeroSites t).card)=4*2^(q+1) at fixed
      rw [pow_succ] at fixed
      omega
    · intro sz
      refine ⟨two,pointShift t,mu,nu,point_shift_involutive t,?_⟩
      rw [point_shift_fixed,sz]
      change 2*(4*2^q)=4*2^(q+1)
      ring
  · change HalfInvolution D ↔ SinglePlane q S
    exact ⟨fun h => False.elim (count (by have := h.1;omega)),fun h => False.elim (count h.1)⟩

#print axioms HalfInvolution
#print axioms half_involution_iff
end
end Erdos722.PathTransport
