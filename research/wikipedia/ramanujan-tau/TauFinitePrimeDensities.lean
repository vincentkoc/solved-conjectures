import TauDilationDensity

/-! # The Euler factors for finitely many prime exponent restrictions -/

open Finset Filter
open scoped Topology
namespace RamanujanTau.ZeroDensity

noncomputable def factor (p : ℕ) : ℝ := (p:ℝ)/(p+1)

noncomputable def mass (S : Finset ℕ) : ℝ := ∏ p ∈ S, factor p

lemma good_le (P : Set ℕ) (X : ℕ) : (goodSet P X).card ≤ X := by
  classical
  have h : goodSet P X ⊆ Icc 1 X := fun n hn => mem_Icc.mpr ⟨(mem_goodSet.mp hn).1,(mem_goodSet.mp hn).2.1⟩
  simpa using card_le_card h

theorem slope_finite (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    HasSlope (fun N => (goodSet (↑S) N).card) (mass S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro ε he
    refine ⟨0,fun N => ?_⟩
    have hg : goodSet (↑(∅ : Finset ℕ)) N = Icc 1 N := by ext; simp [goodSet,EvenAt]
    change |((goodSet (↑(∅ : Finset ℕ)) N).card:ℝ) - mass ∅*N| ≤ ε*N+0
    rw [hg]
    simp [mass, mul_nonneg he.le (Nat.cast_nonneg N)]
  | @insert p S hp ih =>
    have hprime := hS p (mem_insert_self _ _)
    have hprev := ih (fun a ha => hS a (mem_insert_of_mem ha))
    have h := slope_dilation (p := p) hprime.two_le hprev
      (B := fun N => ((goodSet (insert p (↑S : Set ℕ)) N).card:ℝ))
      (fun N => ⟨by positivity, by exact_mod_cast good_le (insert p (↑S : Set ℕ)) N⟩)
      (fun N => by exact_mod_cast good_count_insert hprime (show p ∉ (↑S : Set ℕ) from hp) N)
    have mass_insert : mass (insert p S) = mass S*p/(p+1) := by
      rw [mass,prod_insert hp]
      change _ * mass S = _
      unfold factor
      ring
    rw [mass_insert,Finset.coe_insert]
    exact h

theorem density_finite (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Tendsto (fun N : ℕ => ((goodSet (↑S) N).card:ℝ)/N) atTop (𝓝 (mass S)) :=
  density_of_slope (slope_finite S hS)

#print axioms RamanujanTau.ZeroDensity.good_le
#print axioms RamanujanTau.ZeroDensity.slope_finite
#print axioms RamanujanTau.ZeroDensity.density_finite
end RamanujanTau.ZeroDensity
