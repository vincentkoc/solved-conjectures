import Green39UniformCatalogue

/-! # Polynomial or subexponential catalogues at square-root sample size -/

open Filter Topology Real Green39CatalogueTails Green39UniformCatalogue
open Green39IndependentSliceProbability Green39SampledCentreMaps
open scoped Classical Pointwise

namespace Green39CyclicAffineCatalogue

abbrev Shape (p c : ℕ) := Fin c → (ZMod p)ˣ × ZMod p

def transforms {p c : ℕ} (s : Shape p c) (i : Fin c) : ZMod p ≃ ZMod p :=
  (s i).1.mulLeft.trans (Equiv.addRight (s i).2)

@[simp] theorem transforms_apply {p c : ℕ} (s : Shape p c) (i : Fin c) (x : ZMod p) :
    transforms s i x = ((s i).1 : ZMod p)*x+(s i).2 := rfl

theorem number_shapes (p c : ℕ) [NeZero p] : Fintype.card (Shape p c) ≤ p^(2*c) := by
  classical
  have units : Fintype.card (ZMod p)ˣ ≤ p := by
    simpa using Fintype.card_le_of_injective _ (Units.val_injective (α:=ZMod p))
  simp only [Shape,Fintype.card_fun,Fintype.card_prod,ZMod.card,Fintype.card_fin]
  rw [pow_mul,pow_two]
  gcongr

theorem polynomial_decay (m : ℕ) {b : ℝ} (bp : 0<b) :
    Tendsto (fun k : ℕ => ((k:ℝ)+1)^m * exp (-b*k)) atTop (𝓝 0) := by
  have top : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have dec := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m b bp).comp top
  have fact := dec.mul_const (exp b)
  simp only [zero_mul] at fact
  apply fact.congr
  intro k
  simp only [Function.comp_apply,rpow_natCast,mul_assoc,←exp_add]
  congr 2
  ring

#print axioms transforms_apply
#print axioms number_shapes
#print axioms polynomial_decay

end Green39CyclicAffineCatalogue
