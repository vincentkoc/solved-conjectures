import Erdos722FullFillingTranslations
import Erdos722UnmarkedGoodCount

/-! # Point-isomorphism orbits of the full space of Latin fillings -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

abbrev fillingClass (d : ℕ) (hd : 3≤d) (a : AllFillings d) := classOf (design d hd a)

theorem filling_class_iff {d : ℕ} (hd : 3≤d) (a b : AllFillings d) :
    fillingClass d hd a=fillingClass d hd b ↔ ∃ t : Cube d → Fibre, translateFill a t=b := by
  change classOf (labelledBlocks d _) = classOf (labelledBlocks d _) ↔ _
  rw [class_eq_iff,labelledBlocks,labelledBlocks,relabel_iso_iff]
  constructor
  · rintro ⟨e,h⟩
    have large : 7≤(2^d-4)+4 := by
      have bound := Nat.pow_le_pow_right (by decide : 0<2) hd
      omega
    obtain ⟨t,rfl⟩ := all_path_isomorphisms (pathLabels d (by omega)) large
      (full_compatible d (pathArray d hd) a) (full_compatible d (pathArray d hd) b)
      (path_hypotheses d hd) h
    exact ⟨t,full_recovery d (pathArray d hd) _ _ ((translated_blocks _ a t).symm.trans h)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨_,translated_blocks (pathArray d hd) a t⟩

theorem translate_zero {d : ℕ} (hd : 3≤d) (a : AllFillings d) : translateFill a 0=a := by
  have e : pointForm (1 : Perm (Cube d)) 1 0=1 := by
    apply Equiv.ext
    intro z
    change (z.1,move 1 z.2+0) = z
    rw [move_one,add_zero]
  apply full_recovery d (pathArray d hd)
  rw [← translated_blocks,e]
  change (Equiv.refl _).finsetCongr.finsetCongr _=_
  simp

theorem translate_add {d : ℕ} (hd : 3≤d) (a : AllFillings d) (t u : Cube d → Fibre) :
    translateFill (translateFill a t) u=translateFill a (t+u) := by
  have e : (pointForm (1 : Perm (Cube d)) 1 t).trans (pointForm (1 : Perm (Cube d)) 1 u)=pointForm (1 : Perm (Cube d)) 1 (t+u) := by
    apply Equiv.ext
    rintro ⟨i,x⟩
    change (i,move 1 (move 1 x+t i)+u i)=(i,move 1 x+(t i+u i))
    rw [move_one,move_one,add_assoc]
  apply full_recovery d (pathArray d hd)
  rw [← translated_blocks,← translated_blocks,← translated_blocks,e.symm,
    ← Equiv.finsetCongr_trans,← Equiv.finsetCongr_trans]
  rfl

theorem shifts_free {d : ℕ} (hd : 3≤d) {a : AllFillings d} (free : a∉symmetricFillings d hd) :
    Function.Injective (translateFill a) := by
  intro t u same
  have dbl : u+u=0 := funext fun i => fibre_double (u i)
  have fixed : translateFill a (t+u)=a := by
    rw [← translate_add hd,same,translate_add hd,dbl,translate_zero hd]
  let e := pointForm (1 : Perm (Cube d)) 1 (t+u)
  have eq : e=1 := by
    by_contra ne
    have h := translated_blocks (pathArray d hd) a (t+u)
    rw [fixed] at h
    exact free (mem_filter.mpr ⟨mem_univ _,e,ne,h⟩)
  funext i
  have val := congrArg Prod.snd (Equiv.congr_fun eq (i,0))
  change move 1 0+(t i+u i)=0 at val
  rw [move_one,zero_add] at val
  exact add_right_cancel (val.trans (fibre_double (u i)).symm)

#print axioms fillingClass
#print axioms filling_class_iff
#print axioms translate_zero
#print axioms translate_add
#print axioms shifts_free
end
end Erdos722.PathTransport
