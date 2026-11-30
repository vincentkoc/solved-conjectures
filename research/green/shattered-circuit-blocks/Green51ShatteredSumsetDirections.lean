import Green51CircuitTraceConsequences
import Green51SumsetCircuitAbundance

/-! # Shattered forbidden directions in the binary sumset problem -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51Hyperplane Green51CircuitTrades
open scoped BigOperators Classical Pointwise
namespace Green51CircuitSwitches

theorem sumset_switches (n s : ℕ) (A : Finset (𝔽₂ n)) (density : threshold (2 * s) < (A.dens : ℝ)) :
    (∃ f : (𝔽₂ n) →ₗ[F] F × F, ∀ x ∈ f.ker,x ∈ A + A) ∨
    ∃ w : SwitchWitness (A + A)ᶜ, 2 * s + 3 ≤ w.circuit.card ∧
      w.circuit.card ≤ 3 * w.rows.card + 1105 * (3 * n + 6 - 5 * (2 * s + 3)) + 7656 ∧
      Shatters (A + A)ᶜ (w.rows.map (Function.Embedding.subtype _)) ∧
      ∃ R ∈ shortestFamily (A + A)ᶜ,
        (w.circuit ∩ R).card ≤ 1105 * (3 * n + 6 - 5 * (2 * s + 3)) + 7656 := by
  rcases Green51RowPacking.sumset_alternative n s A density with ker | pres
  · exact Or.inl ker
  obtain ⟨w,low,bound⟩ := from_presentation _ _ _ pres
  obtain ⟨R,fit,overlap⟩ := complementary_circuits w
  exact Or.inr ⟨w,low,bound,shatter_markers w,R,fit,by omega⟩

end Green51CircuitSwitches

#print axioms Green51CircuitSwitches.sumset_switches
