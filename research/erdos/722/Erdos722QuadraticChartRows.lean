import Erdos722PulledCircleSections

/-! An ordinary classical section has a quadratic row equation. Its leading
horizontal coefficient depends on the shear only through u²+u+1. -/
namespace Erdos722.InversivePacking
open Finset OvoidSections
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

def coefficient (u : K) := u^2+u+1

theorem classical_rows (t : Kˣ) (u : K) {B : Finset (Label K)}
    (circ : circle (pulled classicalNorm t u) B) (finiteB : none∉B) :
    ∃ a b c : K,∀ x y,some (x,y)∈B ↔
      (t:K)^2*y^2=((t:K)*x+b)*y+(coefficient u*x^2+a*x+c) := by
  obtain ⟨a,b,c,hit⟩ := ordinary_equation _ circ finiteB
  refine ⟨a,b,c,fun x y ↦ ?_⟩
  rw [hit]
  apply Iff.trans ?_ (char_two_balance _ _)
  simp only [pulled,classicalNorm,coefficient,add_sq,CharTwo.two_eq_zero,zero_mul,add_zero]
  ring_nf

theorem normalized_classical (t : Kˣ) (u : K) {B : Finset (Label K)}
    (circ : circle (pulled classicalNorm t u) B) (finiteB : none∉B) :
    ∃ a b c : K,∀ x y,some (x,y)∈B ↔ y^2=((t:K)⁻¹*x+b)*y+
      (coefficient u/(t:K)^2*x^2+a*x+c) := by
  obtain ⟨a,b,c,h⟩ := classical_rows t u circ finiteB
  refine ⟨a/(t:K)^2,b/(t:K)^2,c/(t:K)^2,fun x y ↦ ?_⟩
  rw [h]
  constructor <;> intro eq
  · field_simp
    linear_combination eq
  · field_simp at eq
    linear_combination eq

#print axioms normalized_classical
#print axioms coefficient
#print axioms classical_rows
end Erdos722.InversivePacking
