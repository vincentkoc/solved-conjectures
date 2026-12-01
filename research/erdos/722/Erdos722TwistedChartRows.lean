import Erdos722PulledCircleSections

/-! The corresponding Suzuki–Tits row keeps the additive Frobenius term
and remembers the shear in the two distinct powers x² and θ(x). -/
namespace Erdos722.InversivePacking
open Finset OvoidSections
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

theorem twisted_rows (θ : K →+* K) (t : Kˣ) (u : K) {B : Finset (Label K)}
    (circ : circle (pulled (titsNorm θ) t u) B) (finiteB : none∉B) :
    ∃ a b c : K,∀ x y,some (x,y)∈B ↔ θ (t:K)*θ y=((t:K)*x+b)*y+
      (x^2*θ x+u*x^2+θ u*θ x+a*x+c) := by
  obtain ⟨a,b,c,hit⟩ := ordinary_equation _ circ finiteB
  refine ⟨a,b,c,fun x y ↦ ?_⟩
  rw [hit]
  apply Iff.trans ?_ (char_two_balance _ _)
  simp only [pulled,titsNorm,map_add,map_mul]
  ring_nf

theorem normalized_twisted (θ : K →+* K) (t : Kˣ) (u : K) {B : Finset (Label K)}
    (circ : circle (pulled (titsNorm θ) t u) B) (finiteB : none∉B) :
    ∃ a b c : K,∀ x y,some (x,y)∈B ↔ θ y=((t:K)/θ (t:K)*x+b)*y+
      ((x^2*θ x+u*x^2+θ u*θ x)/θ (t:K)+a*x+c) := by
  obtain ⟨a,b,c,h⟩ := twisted_rows θ t u circ finiteB
  have nz : θ (t:K)≠0 := (map_ne_zero θ).mpr t.ne_zero
  refine ⟨a/θ (t:K),b/θ (t:K),c/θ (t:K),fun x y ↦ ?_⟩
  rw [h]
  constructor <;> intro eq
  · field_simp
    linear_combination eq
  · field_simp at eq
    linear_combination eq

#print axioms normalized_twisted
#print axioms twisted_rows
end Erdos722.InversivePacking
