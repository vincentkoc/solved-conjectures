import EllipticIndexPrimeMass

/-! Uniform lower-tail estimates for the number of distinct prime divisors of the index
on a translated interval of positive integers. -/

open Finset Real Filter
open scoped Topology Classical
open CarmichaelTotient.LocalMultiplicities (mass hits variance)
open WieferichPrime.BaseDensity (cut cut_bounds errorConstant)

namespace EllipticDivisibilitySequence.PrimitiveFactorCount

noncomputable def fewIndices (A H : ℕ) (t : ℝ) : Finset ℕ :=
  (range H).filter fun i => ((A+i+1).primeFactors.card : ℝ) ≤ t

theorem index_variance_loss {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ A : ℕ,
      ((fewIndices A H ((1-ε)*log (log H))).card : ℝ) * log (log H) ≤
        (28 / ε^2) * H := by
  have ht : Tendsto (fun H : ℕ => log (log (H : ℝ))) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop errorConstant, ht.eventually_ge_atTop (2*errorConstant/ε)]
    with H hH hL hE hE' A
  let L := log (log (H : ℝ))
  let S := (cut H).primesLE
  let T := fewIndices A H ((1-ε)*L)
  change (T.card : ℝ)*L ≤ 28/ε^2*H
  have Lpos : 0 < L := by change 1 ≤ L at hL; linarith
  have hs := sample_mass hH
  change L-errorConstant ≤ mass S ∧ mass S ≤ 2*(L+errorConstant) at hs
  have gap : 2*errorConstant ≤ ε*L := by
    change 2*errorConstant/ε ≤ L at hE'
    linarith only [(div_le_iff₀ hε).mp hE']
  have cardS : S.card ≤ cut H := by
    apply le_trans (card_le_card (t := Icc 1 (cut H)) _)
    · simp
    · intro p hp
      exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le, (Nat.mem_primesLE.mp hp).1⟩
  have cs : (S.card : ℝ)^2 ≤ H := by
    have hb := (cut_bounds H).1
    have h := Nat.pow_le_pow_left cardS 2
    have h' : (cut H)^2 ≤ (cut H)^4 := by
      rcases Nat.eq_zero_or_pos (cut H) with he | he
      · simp [he]
      · exact Nat.pow_le_pow_right he (by decide)
    exact_mod_cast h.trans (h'.trans hb)
  let sqerr := fun i : ℕ => (((hits S (A+i+1)).card : ℝ)-mass S)^2
  have point (i : ℕ) (hi : i ∈ T) : (ε*L/2)^2 ≤ sqerr i := by
    have hh : ((A+i+1).primeFactors.card : ℝ) ≤ (1-ε)*L := (mem_filter.mp hi).2
    have sub : hits S (A+i+1) ⊆ (A+i+1).primeFactors := by
      intro q hq
      obtain ⟨hq, hd⟩ := mem_filter.mp hq
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hq).2, hd, by omega⟩
    have hhit : ((hits S (A+i+1)).card : ℝ) ≤ (A+i+1).primeFactors.card :=
      by exact_mod_cast card_le_card sub
    have hdiff : ε*L/2 ≤ mass S-(hits S (A+i+1)).card := by linarith [hs.1]
    have b := pow_le_pow_left₀ (show 0 ≤ ε*L/2 by positivity) hdiff 2
    dsimp [sqerr]
    linarith only [b]
  have e : (T.card : ℝ)*(ε*L/2)^2 ≤ ∑ i ∈ range H, sqerr i := by
    calc
      _ = ∑ _i ∈ T, (ε*L/2)^2 := by simp
      _ ≤ _ := sum_le_sum point
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg _)
  have v := variance A H S (fun q hq => (Nat.mem_primesLE.mp hq).2)
  change (∑ i ∈ range H, sqerr i) ≤ _ at v
  have upper : mass S ≤ 4*L := by change errorConstant ≤ L at hE; linarith [hs.2]
  have hsum : (T.card : ℝ)*(ε*L/2)^2 ≤ 7*H*L := by
    have h := mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg H)
    have h' := mul_le_mul_of_nonneg_left (show 1 ≤ L from hL) (Nat.cast_nonneg H)
    linarith only [e, v, cs, h, h']
  have hstep : (T.card : ℝ)*L*ε^2 ≤ 28*H := by
    apply le_of_mul_le_mul_right (a := L) _ Lpos
    linarith only [hsum]
  calc
    _ ≤ 28*H/ε^2 := (le_div_iff₀ (sq_pos_of_pos hε)).mpr hstep
    _ = _ := by ring

#print axioms EllipticDivisibilitySequence.PrimitiveFactorCount.index_variance_loss

end EllipticDivisibilitySequence.PrimitiveFactorCount
