import Mathlib

/-! Exact pattern counts when each coordinate can be reversed by a permutation
which preserves both the base set and the other observed signs. -/
namespace Arxiv.«2211.10788».HosoyaCharacterWindows
open Finset
open scoped Classical

noncomputable def cell {ι G : Type*} [Fintype G] (base : G→Prop) (χ : ι→G→ℤ)
    (s : ι→ℤ) (U : Finset ι) : Finset G :=
  univ.filter fun g => base g ∧ ∀ j∈U,χ j g=s j

theorem mem_cell {ι G : Type*} [Fintype G] (base : G→Prop) (χ : ι→G→ℤ)
    (s : ι→ℤ) (T : Finset ι) (g : G) :
    g∈cell base χ s T ↔ base g ∧ ∀ i∈T,χ i g=s i := by simp [cell]

theorem count_cells {ι G : Type*} [Fintype G] (T : Finset ι) (base : G→Prop)
    (χ : ι→G→ℤ) (s : ι→ℤ)
    (values : ∀ i∈T,∀ g,χ i g=1 ∨ χ i g= -1) (signs : ∀ i∈T,s i=1 ∨ s i= -1)
    (toggle : ∀ i∈T,∃ e : G≃G,(∀ g,base (e g)↔base g) ∧
      (∀ g,χ i (e g)= -χ i g) ∧ ∀ j∈T,j≠i → ∀ g,χ j (e g)=χ j g) :
    2^T.card*(cell base χ s T).card=(univ.filter base).card := by
  classical
  suffices h : ∀ U : Finset ι,U⊆T → 2^U.card*(cell base χ s U).card=(univ.filter base).card from
    h T (by rfl)
  intro U
  induction U using Finset.induction_on with
  | empty => simp [cell]
  | @insert i U fresh ih =>
    intro sub
    have iT := sub (mem_insert_self i U)
    have uT := (subset_insert i U).trans sub
    obtain ⟨e,eb,flip,keep⟩ := toggle i iT
    let A := cell base χ s U
    let X := A.filter fun g => χ i g=s i
    let Y := A.filter fun g => χ i g≠s i
    have ea (g : G) : e g∈A ↔ g∈A := by
      simp only [A,cell,mem_filter,mem_univ,true_and,eb]
      suffices h : (∀ j∈U,χ j (e g)=s j) ↔ ∀ j∈U,χ j g=s j from and_congr_right' h
      have eq (j : ι) (hj : j∈U) := keep j (uT hj) (by rintro rfl;exact fresh hj) g
      exact ⟨fun a j h => (eq j h).symm.trans (a j h),fun a j h => (eq j h).trans (a j h)⟩
    have bij (g : G) : e g∈Y ↔ g∈X := by
      simp only [Y,X,mem_filter,ea,flip]
      apply and_congr_right'
      rcases values i iT g with h|h <;> rcases signs i iT with v|v <;> omega
    have same : X.card=Y.card := card_bij (fun g _ => e g)
      (fun g hg => (bij g).mpr hg) (fun _ _ _ _ h => e.injective h)
      (fun g hg => ⟨e.symm g,(bij _).mp (by simpa using hg),e.apply_symm_apply _⟩)
    have part := card_filter_add_card_filter_not (s:=A) (fun g => χ i g=s i)
    change X.card+Y.card=A.card at part
    have eq : cell base χ s (insert i U)=X := by
      ext g
      simp only [X,A,cell,mem_filter,mem_univ,true_and,forall_mem_insert]
      tauto
    rw [eq,card_insert_of_notMem fresh,pow_succ,mul_assoc]
    have half : 2*X.card=A.card := by omega
    rw [half]
    exact ih uT

#print axioms count_cells
end Arxiv.«2211.10788».HosoyaCharacterWindows
