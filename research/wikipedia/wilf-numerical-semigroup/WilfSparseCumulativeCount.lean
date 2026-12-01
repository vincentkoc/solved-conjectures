import WilfSparseOriginalCount
import Mathlib.Data.Nat.Choose.Sum

/-! Cumulative counts at all Wilf-excess cutoffs in the sparse range. -/

set_option pp.fullNames true

namespace WilfNumericalSemigroupConjecture.SparseDefect

open AddSubmonoid Finset

def OriginalAtMost (m c z : ℕ) := {S : AddSubmonoid ℕ // IsNumericalSemigroup S ∧
  m∈S ∧ (∀ x,0 < x → x∈S → m ≤ x) ∧ conductor S=c ∧ embeddingDim S=m ∧
    embeddingDim S*sporadicCount S ≤ conductor S+z}

theorem off_le_of_excess {m K s t : ℕ} (hs : s < m) (hpos : 0 < s)
    (S : OriginalAtMost m (m*K+s+1) (m-1-s+m*t)) : (off S.val m).card ≤ t := by
  have h := S.property.2.2.2.2.2
  rw [S.property.2.2.2.2.1,S.property.2.2.2.1,← excess_arithmetic hs K t,
    sporadic_formula S.property.2.1 hs S.property.2.2.2.1] at h
  have hle := Nat.le_of_mul_le_mul_left h (hpos.trans hs)
  omega

noncomputable def prefixEquiv {m K s t : ℕ} (hs : s < m) (hpos : 0 < s) (hk : 2*t+3 ≤ K) :
    OriginalAtMost m (m*K+s+1) (m-1-s+m*t) ≃
      Σ u : Fin (t+1),Fiber m K s u.val where
  toFun S := ⟨⟨(off S.val m).card,Nat.lt_succ_of_le (off_le_of_excess hs hpos S)⟩,
    S.val,S.property.1,S.property.2.1,S.property.2.2.2.1,rfl⟩
  invFun p := by
    obtain ⟨u,S⟩ := p
    have hu : u.val ≤ t := Nat.le_of_lt_succ u.isLt
    have hk' : 2*u.val+3 ≤ K := by omega
    have hspectrum := Fiber.spectrum hs hpos hk' S
    refine ⟨S.val,S.property.1,S.property.2.1,hspectrum.1,S.property.2.2.1,hspectrum.2.1,?_⟩
    rw [hspectrum.2.1,hspectrum.2.2,S.property.2.2.1,← excess_arithmetic hs]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hu _)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨u,hu⟩,S,hnum,hmem,hc,hoff⟩
    change (off S m).card=u at hoff
    subst u
    rfl

theorem original_cumulative {m K s t : ℕ} (hs : s < m) (hpos : 0 < s) (hk : 2*t+3 ≤ K) :
    Nat.card (OriginalAtMost m (m*K+s+1) (m-1-s+m*t))=(t+(m-2)).choose (m-2) := by
  have hu (u : Fin (t+1)) : 2*u.val+3 ≤ K := by have := u.isLt; omega
  let inst (u : Fin (t+1)) : Finite (Fiber m K s u.val) := Finite.of_equiv _ (Fiber.equiv hs hpos (hu u)).symm
  rw [Nat.card_congr (prefixEquiv hs hpos hk),Nat.card_sigma]
  calc
    _ = ∑ u : Fin (t+1),(m-2).multichoose u.val := by
      apply sum_congr rfl
      intro u _
      rw [Fiber.fiber_count hs hpos (hu u),Nat.multichoose_eq]
    _ = _ := by rw [Fin.sum_univ_eq_sum_range,Nat.sum_range_multichoose]

#print axioms WilfNumericalSemigroupConjecture.SparseDefect.original_cumulative

end WilfNumericalSemigroupConjecture.SparseDefect
