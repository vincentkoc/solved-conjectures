import Green51DecodedTracePartitions

/-! # Transport of Boolean degree and decoding errors to the binary cube -/

open scoped Pointwise

open Finset Green51FibreBalance Green51ReciprocalCubes Green53PolynomialColours
open scoped Classical

namespace Green53TraceColours

abbrev Cube (d : ℕ) := Fin d → F
abbrev E (n : ℕ) := GaloisField 2 (n+4)

noncomputable def coordinates (n : ℕ) : E n ≃ₗ[F] Cube (n+4) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fin_fun,GaloisField.finrank 2 (by omega : n+4≠0)])

theorem degree_pullback {U W : Type*} [AddCommGroup U] [AddCommGroup W]
    (e : U →+ W) {d : ℕ} {f : W → F} (hf : Degree d f) : Degree d (fun x => f (e x)) := by
  induction d generalizing f with
  | zero => intro x;simpa only [map_zero] using hf (e x)
  | succ d ih =>
    intro a
    have eq : fwdDiff a (fun x => f (e x))=fun x => fwdDiff (e a) f (e x) := by
      funext x
      simp only [fwdDiff,map_add]
    rw [eq]
    exact ih (hf (e a))

theorem errors_equiv {U W : Type*} [Fintype U] [Fintype W]
    (e : U ≃ W) (a b : W → F) : errors (a ∘ e) (b ∘ e)=errors a b := by
  classical
  apply Finset.card_equiv e
  intro x
  simp only [mem_filter,mem_univ,true_and,Function.comp_apply]

theorem coord_card (n : ℕ) [Fintype (E n)] : Fintype.card (E n)=2^(n+4) := by
  rw [←Nat.card_eq_fintype_card]
  exact GaloisField.card 2 (n+4) (by omega)

end Green53TraceColours

#print axioms Green53TraceColours.degree_pullback
#print axioms Green53TraceColours.errors_equiv
#print axioms Green53TraceColours.coord_card
