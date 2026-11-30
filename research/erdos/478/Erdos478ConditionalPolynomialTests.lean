import Erdos478RelativePrimeShortfalls
import Erdos478CertifiedBandShortfalls

/-! Relative stopping and deficit probabilities for any positive-density
condition described by the root count of a polynomial with solvable Galois group. -/
namespace Erdos478.SolvableConditioning
open Polynomial Finset Filter Topology BinaryGap FirstCollision FrobeniusCounts StoppedGaps
  ConditionalGaps RootMoments SplittingDensity GapDensity GapSieve GapVariance CollisionLaw GapBands
open scoped Classical
noncomputable section

private theorem change_limit (pit : DegreeOnePrimeIdealTheorem) (P Q : ℕ → Prop) (N : ℕ)
    (same : ∀ p,N<p → p.Prime → (P p ↔ Q p)) {b : ℝ}
    (h : Tendsto (fun X => fraction X Q) atTop (𝓝 b)) :
    Tendsto (fun X => fraction X P) atTop (𝓝 b) := by
  simpa only [sub_add_cancel,zero_add] using (finite_change_fraction pit P Q N same).add h

structure PrimeCondition where
  poly : ℤ[X]
  good : Good poly
  solvable : Group.IsSolvable (rationalSide poly).Gal
  test : ℕ → Prop
  accept : ℕ → Prop
  agreement : ∃ N : ℕ,∀ p,N<p → p.Prime → (accept p ↔ test (primeRoots poly p))
  density : ℝ
  positive : 0<density
  limit : Tendsto (fun X => fraction X accept) atTop (𝓝 density)

theorem relative_crossing (pit : DegreeOnePrimeIdealTheorem) (C : PrimeCondition)
    (f : Schedule) (T : ℕ) (ord : ordered f T) (three : ∀ i<T,2<(f i).val)
    (obs : ∀ i<T,obstructed (f i).val)
    (z : Stakes) (pred : predictable z) (hz : legal z) {c : ℝ} (hc : 0<c) :
    ∃ d : ℝ,d≤1/c ∧ Tendsto (fun X => relative X C.accept (fun p => crossed c z (endpointHistory f p) T))
      atTop (𝓝 d) := by
  let s := window f T
  let K := MarkedField C.poly s
  let : Normal ℚ K := SplittingField.instNormal (markedPolynomial C.poly s)
  let : Group.IsSolvable (rationalSide C.poly).Gal := C.solvable
  obtain ⟨side,gaps⟩ := marked_splits C.good s
  have splits (i : ℕ) (hi : i<T) : ((rationalGap (f i).val).map (algebraMap ℚ K)).Splits :=
    gaps (f i) (mem_image_of_mem f (mem_range.mpr hi))
  obtain ⟨N,eqv⟩ := C.agreement
  have mlim := change_limit pit _ _ N eqv (side_mass_limit K pit C.poly C.good side C.test)
  have mass : sideMass K C.poly C.test=C.density := tendsto_nhds_unique mlim C.limit
  let j := uniform (Aut K) (fun g => if C.test (fixed K C.poly g) ∧ crossed c z (fixedHistory K f g) T
    then (1:ℝ) else 0)
  have jlim := marked_crossing_limit K pit C.poly C.good side C.test f T splits z pred c
  have obsLimit := change_limit pit (fun p => C.accept p ∧ crossed c z (endpointHistory f p) T)
    (fun p => C.test (primeRoots C.poly p) ∧ crossed c z (endpointHistory f p) T)
    N (fun p hp pp => and_congr_left (fun _ => eqv p hp pp)) jlim
  have bound := weighted_side_crossing K side C.test f T ord three obs splits z pred hz hc
  rw [mass] at bound
  refine ⟨j/C.density,(div_le_iff₀ C.positive).mpr ?_,obsLimit.div C.limit C.positive.ne'⟩
  simpa only [one_div,div_eq_inv_mul,mul_one] using bound

theorem relative_prefix_tail (pit : DegreeOnePrimeIdealTheorem) (C : PrimeCondition)
    (f : Schedule) (T : ℕ) (ord : ordered f T) (three : ∀ i<T,2<(f i).val)
    (obs : ∀ i<T,obstructed (f i).val) (q : Selection) (pred : selectedOnPast q) {a t d : ℝ}
    (ht : 0≤t) (hd : 0≤d) (rate : d≤tiltRate a t) (m : ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, relative X C.accept (prefixFailure f q a m T)<Real.exp (-d*m)+ε := by
  let B := Real.exp (tiltRate a t*m)
  let z := selectedStake q t
  obtain ⟨v,bv,lim⟩ := relative_crossing pit C f T ord three obs z (selected_predictable pred t)
    (selected_legal q ht) (c:=B) (Real.exp_pos _)
  have cost : 1/B≤Real.exp (-d*m) := by
    rw [one_div,show B=Real.exp (tiltRate a t*m) from rfl,← Real.exp_neg,Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α:=ℝ) m)]
  obtain ⟨N,exactCount⟩ := every_prefix_exact f T ord
  apply relative_finite_upper pit _ _ (fun p => crossed B z (endpointHistory f p) T) C.positive C.limit N _ _ he
  · intro p hp pp _ hit
    apply shortfall_crosses q ht (hd.trans rate)
    obtain ⟨n,hn,large,low⟩ := hit
    have eq := (exactCount p hp pp q n hn).1
    refine ⟨n,hn,large,?_⟩
    rcases low with low|low
    · simpa only [eq] using low
    · apply le_trans _ low
      exact_mod_cast eq ▸ endpoints_le_missing (chosenLengths f q (endpointHistory f p) n) p
  · intro e ep
    exact lim.eventually_lt_const ((bv.trans cost).trans_lt (lt_add_of_pos_right _ ep))

theorem relative_finite_band (pit : DegreeOnePrimeIdealTheorem) (C : PrimeCondition)
    (s : Finset Nat.Primes) (three : ∀ i∈s,2 < i.val) (obs : ∀ i∈s,obstructed i.val)
    {a t d : ℝ} (ht : 0≤t) (hd : 0≤d) (rate : d≤tiltRate a t) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, relative X C.accept (fun p => ((joined s p).card:ℝ)<a*s.card) <
      Real.exp (-d*s.card)+ε := by
  let f := enumerate s
  have pred : selectedOnPast takeAll := fun _ _ _ _ => rfl
  have step := relative_prefix_tail pit C f s.card (enumerate_ordered s)
    (fun i hi => three _ (enumerate_mem s hi)) (fun i hi => obs _ (enumerate_mem s hi))
    takeAll pred ht hd rate s.card he
  filter_upwards [step] with X hX
  refine lt_of_le_of_lt (relative_mono_on X C.accept ?_) hX
  intro p _ _ low
  refine ⟨s.card,le_rfl,(takeAll_number _ _).ge,Or.inl ?_⟩
  simpa only [takeAll_lengths,f,enumerate_window,takeAll_number] using low.le

#print axioms PrimeCondition
#print axioms relative_crossing
#print axioms relative_prefix_tail
#print axioms relative_finite_band
end
end Erdos478.SolvableConditioning
