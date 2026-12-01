import Erdos349FloorParameterReduction

/-! Executable searches over rational parameters for the two readings of Erdős 349. -/

open Finset

namespace Erdos349Prefix

/-- Exact rational arithmetic for a single prefix. Searching over j semidecides the property. -/
def prefixTest {ι : Type*} [DecidableEq ι] (f : ℕ → ι) (w : ι → ℤ) (c r : ℚ) (j : ℕ) : Bool :=
  let s := sums f w (j+1)
  decide ((3 : ℚ) ≤ (r-1)*(c*r^j) ∧ 3 ≤ (2-r)*(c*r^j) ∧
    ∃ T ∈ s, Ico T (T+w (f (j+1))) ⊆ s)

theorem test_iff {ι : Type*} [DecidableEq ι] (f : ℕ → ι) (w : ι → ℤ) (c r : ℚ) :
    certified f w c r ↔ ∃ j, prefixTest f w c r j = true := by
  apply exists_congr
  intro j
  simp only [prefixTest, decide_eq_true_eq, margin, window, and_assoc]
  have a : (3 : ℝ) ≤ ((r : ℝ) - 1) * ((c : ℝ)*r^j) ↔ (3 : ℚ) ≤ (r-1)*(c*r^j) := by
    exact_mod_cast Iff.rfl
  have b : (3 : ℝ) ≤ (2 - (r : ℝ)) * ((c : ℝ)*r^j) ↔ (3 : ℚ) ≤ (2-r)*(c*r^j) := by
    exact_mod_cast Iff.rfl
  rw [a,b]

def ratTerm (c r : ℚ) (i : ℕ) : ℤ := ⌊c*r^i⌋

theorem term_rat (c r : ℚ) : term (c : ℝ) (r : ℝ) = ratTerm c r := by
  funext i
  simp only [term, ratTerm, ← Rat.cast_pow, ← Rat.cast_mul, Rat.floor_cast]

def valueTest (t r : ℚ) (j : ℕ) : Bool := prefixTest (ratTerm t r) id t r j

def indexTest (t r : ℚ) (j : ℕ) : Bool :=
  prefixTest id (fun i => ratTerm t r (i+1)) (t*r) r j

theorem rational_value_iff {t r : ℚ} (ht : 0 < t) (hr : 1 < r) (h2 : r < 2) :
    Erdos349.IsGoodPair (t : ℝ) (r : ℝ) ↔ ∃ j, valueTest t r j = true := by
  rw [isGoodPair_iff_valueCertificate (by exact_mod_cast ht) (by exact_mod_cast hr)
    (by exact_mod_cast h2)]
  simp only [valueCertificate, term_rat, valueTest]
  exact test_iff _ _ _ _

theorem rational_index_iff {t r : ℚ} (ht : 0 < t) (hr : 1 < r) (h2 : r < 2) :
    IsAddCompleteNatSeq' (fun i : ℕ => ⌊(t : ℝ)*(r : ℝ)^(i+1)⌋) ↔
      ∃ j, indexTest t r j = true := by
  rw [indexed_iff_indexCertificate (by exact_mod_cast ht) (by exact_mod_cast hr)
    (by exact_mod_cast h2)]
  simp only [indexCertificate, term_rat, indexTest, ← Rat.cast_mul]
  exact test_iff _ _ _ _

/-- The source-indexed example recorded in DeepMind issue 6541 passes at the sixth prefix. -/
theorem repeated_index_example : indexTest (180/289) (17/10) 5 = true := by decide +kernel

/-- Starting at exponent zero supplies a finite certificate for this value-set example. -/
theorem initial_value_example : valueTest (5/4) (5/3) 4 = true := by decide +kernel

end Erdos349Prefix

#print axioms Erdos349Prefix.rational_value_iff
#print axioms Erdos349Prefix.rational_index_iff
#print axioms Erdos349Prefix.repeated_index_example
#print axioms Erdos349Prefix.initial_value_example
