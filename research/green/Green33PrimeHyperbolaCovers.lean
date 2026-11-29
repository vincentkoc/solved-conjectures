import Green33HyperbolaCyclicLabels
import Green33SeedMultiples
import Green33AllModulusHexagon
import Mathlib.NumberTheory.PrimesCongruentOne

/-! Prime-field direction covers obtained from arbitrary finite cyclic strict seeds. -/

open Finset Filter Green33StrictReduction
open scoped Topology Classical

namespace Green33Hyperbola

/-- The multiplicative period is one less than the prime field order. -/
structure PrimePeriod where
  period : ℕ+
  prime : (period.val+1).Prime

instance (Q : PrimePeriod) : Fact (Q.period.val+1).Prime := ⟨Q.prime⟩

/-- Arbitrarily large prime fields have multiplicative period divisible by the seed order. -/
theorem prime_multiple (M L : ℕ+) : ∃ Q : PrimePeriod, L ≤ Q.period ∧ M.val ∣ Q.period.val := by
  obtain ⟨p,hp,big,cong⟩ := Nat.exists_prime_gt_modEq_one (L.val+1) M.pos.ne'
  have eq : p-1+1=p := by omega
  let Q : PrimePeriod := ⟨⟨p-1,by have := L.pos; omega⟩,eq ▸ hp⟩
  exact ⟨Q,show L.val ≤ p-1 by omega,(Nat.modEq_iff_dvd' (by omega)).mp cong.symm⟩

/-- A full prime-plane set of the prescribed normalized size with at most a single exception. -/
def OneCornerSize (N : ℕ+) (r ε : ℝ) : Prop :=
  ∀ h : (N.val+1).Prime, letI : Fact (N.val+1).Prime := ⟨h⟩
    ∃ P : Finset (PrimeField N × PrimeField N), AllDirections P ∧
      (outliers P).card ≤ 1 ∧ |(P.card:ℝ)/Real.sqrt N-r| < ε

private theorem one_corner_ratio {N : ℕ+} {A : Finset (ZMod N)} {r ε : ℝ}
    (full : StrictCover A) (near : |(A.card:ℝ)/Real.sqrt N-r| < ε/2)
    (large : 1/Real.sqrt (N:ℝ) < ε/2) : OneCornerSize N r ε := by
  intro h
  let _ : Fact (N.val+1).Prime := ⟨h⟩
  obtain ⟨P,hP,lo,hi,off⟩ := strict_plane N A full
  have hn : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (by positivity)
  have low := div_le_div_of_nonneg_right (show (A.card:ℝ)≤P.card by exact_mod_cast lo) hn.le
  have high := div_le_div_of_nonneg_right (show (P.card:ℝ)≤A.card+1 by exact_mod_cast hi) hn.le
  rw [add_div] at high
  obtain ⟨l,u⟩ := abs_lt.mp near
  exact ⟨P,hP,off,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

private theorem inv_sqrt_small {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ N : ℕ+ in atTop, 1/Real.sqrt (N:ℝ) < ε/2 := by
  have grow := Real.tendsto_sqrt_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp tendsto_PNat_val_atTop_atTop)
  exact (grow.const_div_atTop (1:ℝ)).eventually_lt_const (by linarith)

/-- The entire progression of sufficiently large prime fields works for a finite strict seed. -/
theorem seed_prime_planes {M : ℕ+} {A : Finset (ZMod M)} (full : StrictCover A)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ+ in atTop, M.val ∣ N.val →
      OneCornerSize N ((A.card:ℝ)/Real.sqrt M) ε := by
  filter_upwards [Green33SeedMultiples.seed_ratio full (ε/2) (by linarith),inv_sqrt_small hε] with N hN grow
  intro div
  obtain ⟨B,hB,hnear⟩ := hN div
  exact one_corner_ratio hB hnear grow

/-- The eighteen-label order-130 seed supplies a concrete bound on the prime progression. -/
theorem lewis_prime_planes (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ+ in atTop, 130 ∣ N.val →
    OneCornerSize N (18/Real.sqrt 130) ε := by
  filter_upwards [Green33SeedMultiples.quartic_multiples (ε/2) (by linarith),inv_sqrt_small hε] with N hN grow
  intro div
  obtain ⟨B,hB,hnear⟩ := hN div
  exact one_corner_ratio hB hnear grow

/-- All sufficiently large prime fields allow the all-modulus coefficient √3. -/
theorem all_prime_planes (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ+ in atTop, OneCornerSize N (Real.sqrt 3) ε := by
  filter_upwards [Green33AllModulusHexagon.all_moduli (ε/2) (by linarith),inv_sqrt_small hε] with N hN grow
  obtain ⟨p,R,full,_,hnear⟩ := hN
  exact one_corner_ratio full hnear grow

/-- Every sufficiently large prime plane has an all-direction set of fewer than 2√p points. -/
theorem below_two : ∀ᶠ N : ℕ+ in atTop, ∀ h : (N.val+1).Prime,
    letI : Fact (N.val+1).Prime := ⟨h⟩
    ∃ P : Finset (PrimeField N × PrimeField N), AllDirections P ∧
      (outliers P).card ≤ 1 ∧ (P.card:ℝ) < 2*Real.sqrt (N.val+1:ℝ) := by
  have gap : 0 < 2-Real.sqrt 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  filter_upwards [all_prime_planes _ gap] with N H
  intro h
  let _ : Fact (N.val+1).Prime := ⟨h⟩
  obtain ⟨P,full,off,sz⟩ := H h
  have hn : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hi : (P.card:ℝ)/Real.sqrt N < 2 := by linarith [(abs_lt.mp sz).2]
  refine ⟨P,full,off,((div_lt_iff₀ hn).mp hi).trans_le ?_⟩
  gcongr
  norm_num

end Green33Hyperbola

#print axioms Green33Hyperbola.prime_multiple
#print axioms Green33Hyperbola.seed_prime_planes
#print axioms Green33Hyperbola.lewis_prime_planes
#print axioms Green33Hyperbola.all_prime_planes
#print axioms Green33Hyperbola.below_two
