import Erdos478ForecastErrorExponents
import Erdos478DeficitsWithinGapWords

/-! # Counting forecast errors together with certified losses in the factorial image -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real GapSieve FrobeniusBands
open scoped Classical
noncomputable section

theorem fraction_cover (X : ℕ) (E F G : ℕ → Prop) (h : ∀ p, p.Prime → E p → F p ∨ G p) :
    fraction X E≤fraction X F+fraction X G := by
  let f (Q : ℕ → Prop) := @Finset.filter ℕ Q (fun p => Classical.propDecidable (Q p)) (Nat.primesLE X)
  have mem (Q : ℕ → Prop) (p : ℕ) : p∈f Q ↔ p∈Nat.primesLE X ∧ Q p := by simp only [f,mem_filter]
  have cover : f E⊆f F∪f G := by
    intro p he
    obtain ⟨hp,e⟩ := (mem E p).mp he
    rcases h p (Nat.mem_primesLE.mp hp).2 e with yes|no
    · exact mem_union_left _ ((mem F p).mpr ⟨hp,yes⟩)
    · exact mem_union_right _ ((mem G p).mpr ⟨hp,no⟩)
  have size := (card_le_card cover).trans (card_union_le ..)
  unfold fraction
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast size) (Nat.cast_nonneg _)

/-- Removing an event costs at most its ordinary prime frequency, at every cutoff. -/
theorem fraction_remove (X : ℕ) (G B : ℕ → Prop) :
    fraction X G≤fraction X (fun p => ¬B p ∧ G p)+fraction X B :=
  fraction_cover X _ _ _ (fun p _ h => by by_cases b : B p <;> tauto)

def dyadicCertificate (J p : ℕ) : Prop :=
  let u := GapSieve.hits (family J (2*J)) p
  (1/9:ℝ)*J/log J≤(u.card:ℝ) ∧ ((Ico 1 p).image (fun i => i.factorial%p)).card+u.card≤p-1

theorem joint_forecast (X J : ℕ) (P : Forecast) (t : ℕ) {a b : ℝ}
    (errorsBound : fraction X (fun p => primeErrors (eligible J) P p≤t)<a)
    (imageBound : 1-b<fraction X (dyadicCertificate J)) :
    1-a-b<fraction X (fun p => t<primeErrors (eligible J) P p ∧ dyadicCertificate J p) := by
  have both := fraction_remove X (dyadicCertificate J) (fun p => primeErrors (eligible J) P p≤t)
  simp only [not_le] at both
  linarith

#print axioms fraction_cover
#print axioms fraction_remove
#print axioms joint_forecast
end
end Erdos478.CollisionPatterns
