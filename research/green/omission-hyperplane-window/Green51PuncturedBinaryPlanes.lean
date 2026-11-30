import Green51FullOmissionDiscrepancy

/-! # Half-sized binary planes on the nonzero direction set -/

open scoped Pointwise

namespace Green51OmissionHyperplaneWindow
open Finset Green51GrowingOmissionLaw Green53BasisHoles Module
open scoped Classical
abbrev Bit := ZMod 2
abbrev Form (d : ℕ) := Cube d →ₗ[Bit] Bit
noncomputable def fibre {d : ℕ} (f : Form d) (c : Bit) := univ.filter (fun x => f x=c)

private theorem bits (c : Bit) : c=0 ∨ c=1 :=
  (show ∀ t : Bit, t=0 ∨ t=1 by decide) c

theorem form_onto {d : ℕ} {f : Form d} (hn : f≠0) : Function.Surjective f := by
  have one : ∃ x, f x=1 := by
    by_contra! no
    apply hn
    exact LinearMap.ext fun x => (bits (f x)).resolve_right (no x)
  intro c
  rcases bits c with rfl|rfl
  · exact ⟨0,map_zero f⟩
  · exact one

theorem fibre_halves {d : ℕ} {f : Form d} (hn : f≠0) (c : Bit) :
    2*(fibre f c).card=Fintype.card (Cube d) := by
  have s := form_onto hn
  have eq := AddMonoidHom.card_fiber_eq_of_mem_range f (s c) (s (c+1))
  have total := card_filter_add_card_filter_not (s:= (univ : Finset (Cube d))) (fun x => f x=c)
  have bit : ∀ a b : Bit, a≠b ↔ a=b+1 := by decide
  simp_rw [bit] at total
  rw [card_univ] at total
  unfold fibre
  omega

theorem punctured_balance {n : ℕ} {f : Form (n+2)} (hn : f≠0) (c : Bit) :
    ((sites n)∩fibre f c).card≤((sites n)\fibre f c).card+1 := by
  have bound := card_le_card (inter_subset_right (s₁:=sites n) (s₂:=fibre f c))
  have full := fibre_halves hn c
  have parts := card_sdiff_add_card_inter (sites n) (fibre f c)
  have order : (sites n).card+1=Fintype.card (Cube (n+2)) := by
    simp [sites]
    have := Nat.two_pow_pos (n+2)
    omega
  omega

theorem forms_card (d : ℕ) : Fintype.card (Form d)=2^d := by
  rw [Module.card_eq_pow_finrank (K:=Bit)]
  change (Fintype.card Bit)^(finrank Bit (Module.Dual Bit (Cube d)))=_
  rw [Subspace.dual_finrank_eq,show finrank Bit (Cube d)=d from finrank_fin_fun ..]
  rfl

end Green51OmissionHyperplaneWindow

#print axioms Green51OmissionHyperplaneWindow.form_onto
#print axioms Green51OmissionHyperplaneWindow.fibre_halves
#print axioms Green51OmissionHyperplaneWindow.punctured_balance
#print axioms Green51OmissionHyperplaneWindow.forms_card
