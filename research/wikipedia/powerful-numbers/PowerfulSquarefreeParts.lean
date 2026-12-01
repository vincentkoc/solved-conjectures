import PowerfulRoundedMass
import FormalConjectures.Wikipedia.PowerfulNumbersDensity

/-! The squarefree factor in the representation of a positive powerful integer as a²b³. -/

set_option pp.fullNames true
open Finset Real

namespace PowerfulNumbersDensity.SquarefreeLaw

noncomputable def weight (b : ℕ) : ℝ := if Squarefree b then 1 / √((b:ℝ)^3) else 0

/-- The mark is the squarefree factor b in a²b³. -/
def HasPart (n b : ℕ) : Prop := Squarefree b ∧ ∃ a : ℕ, 0 < a ∧ a^2*b^3=n

noncomputable def marked (x : ℝ) (E : Set ℕ) : ℕ :=
  {n : ℕ | 0<n ∧ n.Powerful ∧ (n:ℝ) ≤ x ∧ ∃ b ∈ E, HasPart n b}.ncard

theorem weight_nonneg (b : ℕ) : 0 ≤ weight b := by
  unfold weight; split <;> positivity

theorem rounded_eq {x : ℝ} (hx : 0 ≤ x) {b : ℕ} (hb : Squarefree b) :
    rounded (√x) weight b = (⌊√(x/(b:ℝ)^3)⌋₊ : ℝ) := by
  simp only [rounded, weight, if_pos hb, sqrt_div hx, mul_one_div]

theorem floor_membership {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (hb : 0 < b) :
    a ≤ ⌊√(x/(b:ℝ)^3)⌋₊ ↔ ((a^2*b^3:ℕ):ℝ) ≤ x := by
  have hb' : (0:ℝ)<(b:ℝ)^3 := by positivity
  rw [Nat.le_floor_iff (sqrt_nonneg _), Real.le_sqrt (by positivity) (div_nonneg hx hb'.le),
    le_div_iff₀ hb']
  push_cast
  rfl

theorem rounded_support {x : ℝ} (hx : 0 ≤ x) {b : ℕ} (hb : ⌊x⌋₊ < b) :
    rounded (√x) weight b = 0 := by
  by_cases hs : Squarefree b
  · have bpos := Nat.pos_of_ne_zero hs.ne_zero
    rw [rounded_eq hx hs, Nat.cast_eq_zero]
    by_contra! h
    have h' := (floor_membership (a:=1) hx bpos).mp (by omega)
    simp only [one_pow, one_mul, Nat.cast_pow] at h'
    have hle : b ≤ b^3 := Nat.le_self_pow (by decide) _
    have hbx : (b:ℝ) ≤ x := (by exact_mod_cast hle : (b:ℝ) ≤ (b:ℝ)^3).trans h'
    exact (Nat.not_le_of_lt hb) (Nat.le_floor hbx)
  · simp [rounded, weight, hs]

theorem marks_all
    (decomp : ∀ {n : ℕ}, 0 < n → n.Powerful → ∃ b, HasPart n b) (x : ℝ) :
    marked x Set.univ = Q x := by
  unfold marked Q
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,
    fun h => ⟨h.1,h.2.1,h.2.2,decomp h.1 h.2.1⟩⟩

#print axioms PowerfulNumbersDensity.SquarefreeLaw.floor_membership
#print axioms PowerfulNumbersDensity.SquarefreeLaw.rounded_support
#print axioms PowerfulNumbersDensity.SquarefreeLaw.marks_all

end PowerfulNumbersDensity.SquarefreeLaw
