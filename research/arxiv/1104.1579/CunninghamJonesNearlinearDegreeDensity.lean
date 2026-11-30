import CunninghamJonesTypicalDivisorWindow
import CunninghamJonesCutoffExcess

/-! Density-one odd degrees and density-one odd parameters for any oscillating L^(1+o(1)) cutoff. -/
namespace CunninghamChain.JonesFactorCounting
open Nat Finset Filter Real
open scoped Classical Topology
noncomputable section

theorem almost_all_odd_degrees {J : ℕ→ℕ}
    (subpower : ∀ K : ℕ, 0<K → ∀ᶠ L : ℕ in atTop, (J L)^K≤L^(K+1)) :
    ∃ G : ℕ→Prop, (∀ j,G j → Odd j) ∧
      Tendsto (fun X : ℕ => (((oddParameters X).filter G).card:ℝ)/(oddParameters X).card) atTop (𝓝 1) ∧
      Tendsto (fun T : ℕ => (((oddParameters T).filter (fun t => ∀ j : ℕ, G j →
        j≤J (Nat.log 2 t) → Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ)))).card:ℝ)/
          (oddParameters T).card) atTop (𝓝 1) := by
  let H := degreeEnvelope (degreeExcess J)
  let G := fun j => Odd j ∧ hasOrderDivisor (H (Nat.log 2 j)) j
  have mon : Monotone H := envelope_monotone _
  have grow : Tendsto H atTop atTop := envelope_grows _
  have slow : Tendsto (fun n : ℕ => (H n:ℝ)/n) atTop (𝓝 0) := envelope_sublinear _ (excess_sublinear subpower)
  refine ⟨G,fun j h => h.1,?_,?_⟩
  · have eq (X : ℕ) : @Finset.filter ℕ G (fun j => Classical.propDecidable (G j)) (oddParameters X) =
        (oddParameters X).filter (fun j => hasOrderDivisor (H (Nat.log 2 j)) j) := by
      ext j
      simp only [mem_filter,G]
      constructor
      · rintro ⟨mem,_,ok⟩;exact ⟨mem,ok⟩
      · rintro ⟨mem,ok⟩;exact ⟨mem,(mem_filter.mp mem).2.2,ok⟩
    apply (typical_odd_divisors H mon grow slow).congr
    intro X
    exact congrArg (fun S : Finset ℕ => (S.card:ℝ)/(oddParameters X).card) (eq X).symm
  · apply promote_parameter_density (typical_divisor_window H mon grow slow)
    filter_upwards [log_two_tendsto.eventually_ge_atTop 1] with t large stable
    intro j good small
    exact stable j good.1 good.2 ((Nat.mul_le_mul_left 4096 small).trans (cutoff_le_envelope large))

#print axioms almost_all_odd_degrees
end
end CunninghamChain.JonesFactorCounting
