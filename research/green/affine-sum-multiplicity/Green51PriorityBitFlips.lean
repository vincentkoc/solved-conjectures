import Green51PriorityCubeCoordinates
import Green50Sharp

/-! # A balanced subset with an exact data-complement translation -/

open scoped Pointwise

open Finset Green50Sharp Green50Downsets Green51PriorityAddress
open scoped Classical
namespace Green51PriorityCube

variable {n m s t : ℕ}

def anti (e : Positions m s t ≃ Fin n) : Cube n :=
  fun j => Sum.elim (Sum.elim (fun _ => 1) (fun _ => 0)) (fun _ => 0) (e.symm j)

noncomputable def selected (e : Positions m s t ≃ Fin n) (code : Cube s ≃ Index m) : Finset (Cube n) :=
  univ.filter (fun x => x (e (.inl (.inl (winner e code x)))) = 0)

theorem mem_selected (e : Positions m s t ≃ Fin n) (code : Cube s ≃ Index m) (x : Cube n) :
    x ∈ selected e code ↔ x (e (.inl (.inl (winner e code x)))) = 0 := by
  simp only [selected,mem_filter,mem_univ,true_and]

theorem key_unchanged (e : Positions m s t ≃ Fin n) (code : Cube s ≃ Index m) (x z : Cube n)
    (i : Index m) (clean : ∀ j, z (e (.inl (.inr (i,j)))) = 0) :
    (layout e code (z+x)).1 i = (layout e code x).1 i := by
  apply congrArg code
  funext j
  change z _+x _=x _
  rw [clean,zero_add]

theorem winner_anti (e : Positions m s t ≃ Fin n) (code : Cube s ≃ Index m) (x : Cube n) :
    winner e code (anti e+x) = winner e code x := by
  apply congrArg read
  funext i
  apply key_unchanged
  intro j
  simp [anti]

theorem selected_half (e : Positions m s t ≃ Fin n) (code : Cube s ≃ Index m) :
    2*(selected e code).card = 2^n := by
  have flip (x : Cube n) : x ∈ selected e code ↔ (anti e+x) ∉ selected e code := by
    simp only [mem_selected,winner_anti,Pi.add_apply,anti,Equiv.symm_apply_apply,Sum.elim_inl]
    exact (show ∀ u:ZMod 2, u=0 ↔ ¬1+u=0 by decide) _
  have eq := card_equiv (s:=selected e code) (t:=(selected e code)ᶜ) (Equiv.addLeft (anti e))
    (fun x => (flip x).trans mem_compl.symm)
  have cap : (selected e code).card ≤ 2^n := by simpa [Cube] using card_le_univ (selected e code)
  rw [card_compl,show Fintype.card (Cube n)=2^n by simp [Cube]] at eq
  omega

def rowOf : Positions m s t → Index m :=
  Sum.elim (Sum.elim id Prod.fst) (fun _ => 0)

noncomputable def touched (e : Positions m s t ≃ Fin n) (v : Cube n) : Finset (Index m) :=
  (supp v).image (fun j => rowOf (e.symm j))

theorem clean_row (e : Positions m s t ≃ Fin n) (v : Cube n) (u : Positions m s t)
    (clean : rowOf u ∉ touched e v) : v (e u) = 0 := by
  by_contra bad
  exact clean (mem_image.mpr ⟨e u,by simpa only [supp,mem_filter,mem_univ,true_and] using bad,by simp⟩)

theorem touch_bound (e : Positions m s t ≃ Fin n) (v : Cube n) :
    (touched e v).card ≤ (supp v).card := card_image_le

end Green51PriorityCube

#print axioms Green51PriorityCube.anti
#print axioms Green51PriorityCube.selected
#print axioms Green51PriorityCube.mem_selected
#print axioms Green51PriorityCube.key_unchanged
#print axioms Green51PriorityCube.winner_anti
#print axioms Green51PriorityCube.selected_half
#print axioms Green51PriorityCube.rowOf
#print axioms Green51PriorityCube.touched
#print axioms Green51PriorityCube.clean_row
#print axioms Green51PriorityCube.touch_bound
