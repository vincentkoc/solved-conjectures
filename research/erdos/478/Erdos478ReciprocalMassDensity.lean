import Erdos478ReciprocalReturnMass
import Erdos478PrimeProportions

/-! Lower tails for the sum of reciprocals of prime-sized nearest returns, after arbitrary deletions. -/
namespace Erdos478.ReturnSpectrum
open Finset Filter Topology GapDensity RootMoments GapVariance
open scoped Classical
noncomputable section

private theorem outside_small {Q : ℕ → Prop} {D : ℝ}
    (small : ∀ p, p.Prime → ¬Q p → weightedDeficit reciprocalPrime p≤D)
    (S : Finset Nat.Primes) (hD : D≤mass S/2) (pos : 0<mass S) :
    ∃ B : ℕ, ∀ p, p.Prime → (mass S/2)^2*(if B<p ∧ ¬Q p then (1:ℝ) else 0)≤majorSum S p := by
  obtain ⟨B,compare⟩ := prime_mass_bound S
  refine ⟨B,fun p hp => ?_⟩
  apply le_trans _ (square_le S p hp)
  split
  · next h =>
      have loss := small p hp h.2
      have gap := compare p h.1 hp
      have lo : mass S/2 ≤ -(∑ i∈S, centered i p) := by linarith only [loss,gap,hD]
      simpa only [mul_one,sq,neg_mul_neg] using
        mul_self_le_mul_self (by linarith only [pos] : 0≤mass S/2) lo
  · rw [mul_zero]; exact sq_nonneg _

theorem vanishing_exceptions (A : PrimeAverage) {Q : ℕ → Prop} {D : ℝ}
    (small : ∀ p, p.Prime → ¬Q p → weightedDeficit reciprocalPrime p≤D) :
    Tendsto (fun X => A.avg X (fun p => if Q p then (0:ℝ) else 1)) atTop (𝓝 0) := by
  let bad (p : ℕ) : ℝ := if Q p then 0 else 1
  change Tendsto (fun X => A.avg X bad) atTop (𝓝 0)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    apply Eventually.of_forall fun X => ha.trans_le ?_
    have nn (p : ℕ) : 0≤bad p := by unfold bad; split <;> norm_num
    simpa only [map_zero] using A.mono X (a:=0) (b:=bad) (fun p _ => nn p)
  · intro e ep
    obtain ⟨S,much⟩ := unbounded_mass (max (2*D) (24/e))
    let M := mass S
    have md : D≤M/2 := by have := (le_max_left ..).trans_lt much;dsimp only [M];linarith
    have large : 24/e<M := (le_max_right ..).trans_lt much
    have mp : 0<M := (div_pos (by norm_num) ep).trans large
    have me : 12/M<e/2 := by
      apply (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      rw [div_mul_eq_mul_div,div_lt_iff₀ mp]
      linarith only [(div_lt_iff₀ ep).mp large]
    obtain ⟨B,tailBound⟩ := outside_small small S md mp
    let tail (p : ℕ) : ℝ := if B<p ∧ ¬Q p then 1 else 0
    have discarded := A.finite_change (a:=bad) (b:=tail) B (by
      intro p h _;by_cases q : Q p <;> simp [bad,tail,h,q])
    have lim := (major_limit A S).eventually_lt_const (show 2*mass S<3*M by dsimp [M] at *;linarith)
    filter_upwards [lim,discarded.eventually_lt_const (show (0:ℝ)<e/2 by positivity)] with X hx he
    have m := A.mono X (a:=(M/2)^2 • tail) (b:=majorSum S) (fun p hp => tailBound p hp)
    rw [map_smul,smul_eq_mul] at m
    have hb : A.avg X tail<12/M := by
      apply (lt_div_iff₀ mp).mpr
      apply lt_of_mul_lt_mul_left (a:=M) _ mp.le
      nlinarith only [m.trans_lt hx]
    linarith only [he,hb,me]

theorem adaptive_reciprocal_density (pit : DegreeOnePrimeIdealTheorem) (x : ℝ) (r : ℕ) :
    Tendsto (fun X => (((Nat.primesLE X).filter (fun p => ∀ R : Finset ℕ,
      R.card≤r → x≤removedMass p R)).card:ℝ)/(Nat.primesLE X).card) atTop (𝓝 1) := by
  let Q (p : ℕ) := ∀ R : Finset ℕ, R.card≤r → x≤removedMass p R
  have small (p : ℕ) (hp : p.Prime) (fail : ¬Q p) : weightedDeficit reciprocalPrime p≤x+r := by
    dsimp only [Q] at fail
    push Not at fail
    obtain ⟨R,hr,loss⟩ := fail
    have size : (R.card:ℝ)≤r := Nat.cast_le.mpr hr
    linarith only [deletion_cost hp R,size,loss]
  let A := countingAverage pit
  have lim := (constant_mean A).sub (vanishing_exceptions A small)
  rw [sub_zero] at lim
  apply lim.congr
  intro X
  rw [←map_sub]
  change (Nat.primeCounting X:ℝ)⁻¹*(∑ p∈Nat.primesLE X, (1-(if Q p then (0:ℝ) else 1)))=_
  rw [←Nat.primesLE_card_eq_primeCounting,div_eq_inv_mul]
  congr 1
  rw [card_filter];push_cast
  apply sum_congr rfl
  intro p _
  change 1-(if Q p then (0:ℝ) else 1)=(if Q p then (1:ℝ) else 0)
  by_cases h : Q p <;> simp [h]

#print axioms vanishing_exceptions
#print axioms adaptive_reciprocal_density
end
end Erdos478.ReturnSpectrum
