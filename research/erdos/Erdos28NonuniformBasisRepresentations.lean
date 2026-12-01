import Erdos28WindowCoverWidth

/-! On each window the recognizing program may change with the length,
the block width and the layer. Small widths on sufficiently large
windows force the literal Erdős 28 conclusion for an asymptotic basis. -/

open Filter AdditiveCombinatorics Erdos28PaddedDigitRectangles Erdos28LayeredStateRectangles
  Erdos28WindowCoverWidth
open scoped Pointwise

namespace Erdos28NonuniformBasisRepresentations

def small_windows (A : Set ℕ) : Prop :=
  ∀ n L : ℕ,∃ B w : ℕ,2 ≤ B ∧ L ≤ B ∧ 2*w^n ≤ B ∧ ∃ P : Program B n (Fin w),
    ∀ x,number x∈A ↔ ∃ σ,run P σ x

theorem large_rep (A : Set ℕ) (windows : small_windows A) (C : ℕ) (cover : ∀ z,C≤z → z∈A+A)
    (h : ℕ) : ∃ z,2^(h+1) ≤ sumRep A z := by
  obtain ⟨B,w,hb,hl,hw,P,rec⟩ := windows (4*h+3) (2*C)
  by_contra! none
  have large : 2*C ≤ B^(4*h+4) := hl.trans (le_self_pow (by omega) (by omega))
  have bound := polynomial_width P A C cover rec (fun z _ => none z) (by omega) large
  rw [Fintype.card_fin] at bound
  have high : B < B^(h+2) := by
    calc
      B = B^1 := (pow_one B).symm
      _ < _ := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

theorem host_limsup (A : Set ℕ) (cofinite : (A+A)ᶜ.Finite) (windows : small_windows A) :
    limsup (fun z : ℕ => (sumRep A z : ℕ∞)) atTop = ⊤ := by
  obtain ⟨c,hc⟩ := cofinite.bddAbove
  have cover (z : ℕ) (hz : c+1≤z) : z∈A+A := by
    by_contra no
    have := hc (show z∈(A+A)ᶜ from no)
    omega
  apply ENat.eq_top_iff_forall_ge.mpr
  intro k
  apply le_limsup_of_frequently_le'
  rw [frequently_atTop]
  intro m
  obtain ⟨z,hz⟩ := large_rep A windows (c+1) cover (max m k)
  have upper : sumRep A z ≤ z+1 := by
    classical
    rw [sumRep_def,←Finset.Nat.card_antidiagonal z]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hp : max m k+1 < 2^(max m k+1) := Nat.lt_two_pow_self
  have mk := le_max_left m k
  have kk := le_max_right m k
  refine ⟨z,by omega,?_⟩
  exact_mod_cast (by omega : k ≤ sumRep A z)

theorem subpolynomial_programs (A : Set ℕ) (b : ℕ) (hb : 2 ≤ b) (w : ℕ → ℕ → ℕ)
    (size : ∀ n k,∀ᶠ l : ℕ in atTop,(w n l)^k ≤ b^l)
    (prog : ∀ n l,∃ P : Program (b^l) n (Fin (w n l)),∀ x,number x∈A ↔ ∃ σ,run P σ x) :
    small_windows A := by
  intro n L
  obtain ⟨l,sl,hl⟩ := ((size n (n+1)).and (eventually_ge_atTop (max L 2))).exists
  have growth : l < b^l := (show l<2^l from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hb l)
  have b2 : 2 ≤ b^l := by omega
  have low : 2*(w n l)^n ≤ b^l := by
    by_cases hw : 2 ≤ w n l
    · apply le_trans _ sl
      rw [pow_succ,mul_comm]
      exact Nat.mul_le_mul_left _ hw
    · have z := Nat.pow_le_pow_left (by omega : w n l ≤ 1) n
      simp only [one_pow] at z
      omega
  exact ⟨b^l,w n l,b2,by omega,low,prog n l⟩

end Erdos28NonuniformBasisRepresentations
