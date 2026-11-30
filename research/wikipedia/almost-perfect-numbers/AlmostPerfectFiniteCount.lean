import AlmostPerfectCanonicalCover

/-! # Finite counting bound for the negative unit shift -/

open Finset Nat
open scoped ArithmeticFunction.sigma

namespace AlmostPerfectNumbers.NegativeShift
open QuasiperfectNumbers.DivisorSpacing

open Classical in
/-- Positive integers up to X with odd divisor sum and n ∣ σ(n)+1. -/
noncomputable def solutions (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter OddSigmaMinusOne

theorem finite_count {T j D Y : ℕ} (ht : 0 < T) (hj : 0 < j) (hd : 0 < D) (hy : 0 < Y)
    (cap : 2*Y ≤ T^(2*j)) (scale : 4*T^2*D^2 ≤ Y)
    (supportBound : 2^(2^(3*(8*j*j+1))) ≤ T)
    (tau : ∀ a : ℕ, 0 < a → a ≤ 4*(T^(4*j))^4 → a.divisors.card ≤ T) :
    ((solutions ((T^(4*j))^2)).card : ℝ) ≤ (Y:ℝ) + 2*((T:ℝ)+2)*(T:ℝ)*
      ((T:ℝ)^(4*j)*(2/(D:ℝ)^2) + (T:ℝ)^(2*j)*((T+1)*T)) := by
  classical
  let M := T^(4*j)
  let E := carrierSet T j D
  have mp : 0 < M := pow_pos ht _
  have cover : solutions (M^2) ⊆ Icc 1 Y ∪ candidates M (T+1) E := by
    intro n hn
    obtain ⟨hi,sol⟩ := mem_filter.mp hn
    obtain ⟨hp,upper⟩ := mem_Icc.mp hi
    by_cases small : n ≤ Y
    · exact mem_union_left _ (mem_Icc.mpr ⟨hp,small⟩)
    apply mem_union_right _
    apply canonical_coverage hp sol hy (by omega) upper cap scale
    apply tau _ hp
    calc
      n ≤ M^2 := upper
      _ ≤ M^4 := Nat.pow_le_pow_right mp (by decide)
      _ ≤ 4*M^4 := by omega
  have window : E ⊆ Icc D M := by
    intro e he
    obtain ⟨_,_,h⟩ := mem_biUnion.mp he
    exact (mem_filter.mp h).1
  have hb (r : ℕ) (hr : r ∈ Icc 1 2) (e : ℕ) (he : e ∈ E) : (σ 1 (r*e^2)).divisors.card ≤ T := by
    obtain ⟨rp,ru⟩ := mem_Icc.mp hr
    obtain ⟨lo,up⟩ := mem_Icc.mp (window he)
    have ep := hd.trans_le lo
    apply tau
    · exact ArithmeticFunction.sigma_pos 1 _ (Nat.mul_pos rp (pow_pos ep _)).ne'
    · calc
        _ ≤ (r*e^2)^(1+1) := ArithmeticFunction.sigma_le_pow_succ 1 _
        _ ≤ (2*M^2)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul ru (Nat.pow_le_pow_left up _)) _
        _ = 4*M^4 := by ring
  have cc := candidate_count E hd window hb (K := T+1) (M := M)
  have cardE : (E.card:ℝ) ≤ (T:ℝ)^(2*j)*((T+1)*T) := by
    exact_mod_cast carrier_count T j D hj hd supportBound
  have cardC : (solutions (M^2)).card ≤ Y+(candidates M (T+1) E).card := by
    simpa using (card_le_card cover).trans (card_union_le _ _)
  push_cast at cc
  calc
    _ ≤ (Y:ℝ)+(candidates M (T+1) E).card := by exact_mod_cast cardC
    _ ≤ (Y:ℝ)+ 2*((T:ℝ)+1+1)*(T*((M:ℝ)*(2/(D:ℝ)^2)+E.card)) := by linarith only [cc]
    _ ≤ (Y:ℝ)+ 2*((T:ℝ)+1+1)*(T*((M:ℝ)*(2/(D:ℝ)^2)+(T:ℝ)^(2*j)*((T+1)*T))) := by gcongr
    _ = _ := by dsimp [M]; push_cast; ring

end AlmostPerfectNumbers.NegativeShift

#print axioms AlmostPerfectNumbers.NegativeShift.finite_count
