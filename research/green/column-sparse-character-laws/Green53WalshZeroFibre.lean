import Green53WalshCosetRatios

/-! # Cubic excess for zero-sum subsets of distinct nonzero parity rows -/

open scoped Pointwise

namespace Green53WalshSyndromeCounts
open Finset
open scoped Classical
variable {J : Type*} [Fintype J]

theorem empty_mass (w : ℝ) : mass (∅ : Finset (V J)) 0 w = 1 := by
  classical
  have h : subsets (∅ : Finset (V J)) 0={∅} := by ext T; simp [subsets]; aesop
  simp [mass,h]

theorem zero_weight (A : Finset (V J)) (D : ℕ) {w : ℝ} (hw : 0≤w)
    (small : 2*(D:ℝ)*w≤1) : 0∉A → (∀ j,(active A j).card≤D) →
    mass A 0 w ≤ (1+2*(D:ℝ)*w^3)^A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [empty_mass]
  | @insert r A ra ih =>
    intro none deg
    have na : 0∉A := fun h => none (mem_insert_of_mem h)
    have nr : r≠0 := fun eq => none (eq ▸ mem_insert_self r A)
    have da (j:J) : (active A j).card≤D :=
      (card_le_card (active_mono (subset_insert r A) j)).trans (deg j)
    have bound := missing_mass A D hw small da r nr ra
    rw [insert_mass A 0 r ra,zero_add,card_insert_of_notMem ra,pow_succ]
    calc
      _ ≤ mass A 0 w + w*(2*(D:ℝ)*w^2*mass A 0 w) := add_le_add_right (mul_le_mul_of_nonneg_left bound hw) _
      _ = mass A 0 w*(1+2*(D:ℝ)*w^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (ih na da) (by positivity)
end Green53WalshSyndromeCounts

#print axioms Green53WalshSyndromeCounts.empty_mass
#print axioms Green53WalshSyndromeCounts.zero_weight
