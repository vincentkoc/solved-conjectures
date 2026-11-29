import Green51ColourClasses

/-! # Counting assignments with one prescribed colour class -/

open scoped Pointwise

open Finset Fintype
open scoped Classical
namespace Green51ColouredSubbases

variable {G : Type*} [DecidableEq G] {L : ℕ}

noncomputable def choices (A B : Finset G) (i : Fin L) (x : A) : Finset (Fin L) :=
  if x.val∈B then {i} else univ.erase i

theorem words_for_cell (A B : Finset G) (sub : B⊆A) (i : Fin L) :
    univ.filter (fun f : A → Fin L => cell A f i=B) = piFinset (choices A B i) := by
  classical
  ext f
  simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
  constructor
  · intro eq x
    have iff : x.val∈B ↔ f x=i := eq ▸ in_cell f i x
    by_cases m : x.val∈B
    · simp [choices,m,iff.mp m]
    · simp [choices,m,mt iff.mpr m]
  · intro h
    ext x
    by_cases xm : x∈A
    · let y : A := ⟨x,xm⟩
      change y.val∈cell A f i ↔ y.val∈B
      rw [in_cell]
      have choice := h y
      by_cases yes : y.val∈B
      · simpa [choices,yes] using choice
      · simpa [choices,yes] using choice
    · exact ⟨fun xh => False.elim (xm (cell_sub A f i xh)),fun xh => False.elim (xm (sub xh))⟩

theorem cell_word_count (A B : Finset G) (sub : B⊆A) (i : Fin L) :
    (univ.filter (fun f : A → Fin L => cell A f i=B)).card=(L-1)^(A\B).card := by
  classical
  rw [words_for_cell A B sub i,Fintype.card_piFinset]
  have l (x : A) : (choices A B i x).card=if x.val∈B then 1 else L-1 := by
    by_cases yes : x.val∈B <;> simp [choices,yes,card_erase_of_mem (mem_univ i)]
  simp_rw [l]
  rw [←(Finset.attach_eq_univ : A.attach=univ)]
  rw [prod_attach A (fun x : G => if x∈B then 1 else L-1)]
  rw [prod_ite]
  simp only [prod_const_one,one_mul,prod_const]
  congr 1
  congr 1
  ext x
  simp

end Green51ColouredSubbases

#print axioms Green51ColouredSubbases.choices
#print axioms Green51ColouredSubbases.words_for_cell
#print axioms Green51ColouredSubbases.cell_word_count
