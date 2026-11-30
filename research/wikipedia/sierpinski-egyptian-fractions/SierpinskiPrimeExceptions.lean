import SierpinskiPrimeShiftVariance
import SierpinskiNegativeSampleMass

/-! # Counting prime exceptions for the least first denominator -/

namespace SierpinskiEgyptianFractionConjecture.FixedFirst
open Finset Real Filter CunninghamChain.PrivateFactors ElliottHalberstamConjecture
open scoped Topology Classical
noncomputable section

def scarce (X : ℕ) (s : ℝ) := X.primesLE.filter fun p ↦
  5 < p ∧ (6:ℝ)*(tails p (first p)).ncard < (3:ℝ)^s

private theorem samples {y q : ℕ} (hq : q ∈ moduli 1 y) : q.Prime ∧ q ≤ y ∧ 8 < q := by
  obtain ⟨mem,high⟩ := mem_filter.mp hq
  exact ⟨(Nat.mem_primesLE.mp mem).2,(Nat.mem_primesLE.mp mem).1,high⟩

private theorem neg_samples {y q : ℕ} (hq : q ∈ negativeSample y) : q.Prime ∧ q ≤ y ∧ q%4=3 := by
  obtain ⟨mem,pr,mark⟩ := mem_filter.mp hq
  exact ⟨pr,by simpa using mem_range.mp mem,mark⟩

private theorem scarce_subset (X y : ℕ) {s a b : ℝ} (le : s ≤ a) (bp : 0 < b) :
    scarce X s ⊆ shortfalls X (moduli 1 y) (Icc 1 4) a ∪ shortfalls X (negativeSample y) {4} b := by
  intro p hp
  obtain ⟨mem,large,lt⟩ := mem_filter.mp hp
  have pr := (Nat.mem_primesLE.mp mem).2
  obtain ⟨lo,hi,_⟩ := prime_remainder pr large
  by_contra fail
  have all : ¬ (∃ t ∈ Icc 1 4, ((hits (moduli 1 y) p t).card:ℝ)<a) := by
    intro bad;exact fail (mem_union_left _ (mem_filter.mpr ⟨mem,bad⟩))
  have sa : s ≤ ((hits (moduli 1 y) p (remainder p)).card:ℝ) :=
    le.trans (le_of_not_gt (fun bad ↦ all ⟨_,mem_Icc.mpr ⟨lo,hi⟩,bad⟩))
  have neg : (hits (negativeSample y) p 4).Nonempty := by
    by_contra! bad
    have zero : (hits (negativeSample y) p 4).card=0 := by simp [bad]
    exact fail (mem_union_right _ (mem_filter.mpr ⟨mem,4,mem_singleton_self _,by simpa [zero] using bp⟩))
  have enough := multiplicity_of_hits (S:=moduli 1 y) (U:=negativeSample y) pr large
    (fun q h ↦ ⟨(samples h).1,by have := (samples h).2.2;omega⟩)
    (fun q h ↦ ⟨(neg_samples h).1,(neg_samples h).2.2⟩) (fun _ ↦ neg)
  have firstStep : (3:ℝ)^s ≤ (3:ℝ)^(hits (moduli 1 y) p (remainder p)).card := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) sa
  exact lt.not_ge (firstStep.trans (by exact_mod_cast enough))

theorem prime_exception_bound (bv : CunninghamChain.PrimeSeedSieve.BombieriVinogradov) {ε : ℝ}
    (ep : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((scarce X ((1-ε)*loglogN X)).card:ℝ)*loglogN X ≤ C*X.primeCounting := by
  let θ := min (ε/2) (1/2)
  have tp : 0 < θ := lt_min (by linarith) (by norm_num)
  have th : θ ≤ 1/2 := min_le_right ..
  have te : θ ≤ ε/2 := min_le_left ..
  refine ⟨48/θ^2+96,by positivity,?_⟩
  filter_upwards [moving_mass,negative_moving_mass,discrepancy_small bv,loglog_top.eventually_ge_atTop 4,
    loglog_top.eventually_ge_atTop ((3-log (1/8:ℝ))/θ)] with X main neg err big high
  let L := loglogN X
  let y := sampleCut X
  let S := moduli 1 y
  let U := negativeSample y
  have lower : L+log (1/8:ℝ)-3 ≤ mass S := by
    simpa only [S,y,L,Nat.cast_one,show (2:ℝ)*1+1=3 by norm_num] using main 1
  change L/4 ≤ mass U at neg
  change 4 ≤ L at big
  change (3-log (1/8:ℝ))/θ ≤ L at high
  have m1 : (1-θ)*L ≤ mass S := by have := (div_le_iff₀ tp).mp high; linarith
  have half : L/2 ≤ mass S := by nlinarith [mul_nonneg (sub_nonneg.mpr th) (show 0 ≤ L by linarith)]
  have le : (1-ε)*L ≤ mass S-θ*mass S := by
    have a := mul_le_mul_of_nonneg_left m1 (by linarith : 0 ≤ 1-θ)
    nlinarith [mul_nonneg (sq_nonneg θ) (show 0 ≤ L by linarith),mul_nonneg (show 0 ≤ ε-2*θ by linarith) (show 0 ≤ L by linarith)]
  have bp : 0 < mass U-(1/2)*mass U := by linarith
  have full := relative_shortfall S (Icc 1 4) tp
    (fun q h ↦ ⟨(samples h).1,(samples h).2.1⟩)
    (fun t ht q hq ↦ by
      obtain ⟨lo,hi⟩ := mem_Icc.mp ht
      obtain ⟨pq,_,high⟩ := samples hq
      exact (pq.coprime_iff_not_dvd.mpr (fun dv ↦ (Nat.le_of_dvd lo dv).not_gt (by omega))).symm)
    (by linarith : 1 ≤ mass S) err
  have nbound := relative_shortfall U {4} (by norm_num : (0:ℝ)<1/2)
    (fun q h ↦ ⟨(neg_samples h).1,(neg_samples h).2.1⟩)
    (fun t ht q hq ↦ by
      rw [mem_singleton.mp ht]
      obtain ⟨pq,_,mark⟩ := neg_samples hq
      rw [Nat.coprime_comm,pq.coprime_iff_not_dvd]
      intro dvd
      have le := Nat.le_of_dvd (by decide : 0<4) dvd
      interval_cases q <;> norm_num at *)
    (by linarith : 1 ≤ mass U) err
  let A := (shortfalls X S (Icc 1 4) (mass S-θ*mass S)).card
  let B := (shortfalls X U {4} (mass U-(1/2)*mass U)).card
  have count := (card_le_card (scarce_subset X y le bp)).trans (card_union_le ..)
  change (scarce X ((1-ε)*L)).card ≤ A+B at count
  change (A:ℝ)*mass S ≤ (6*((Icc 1 4:Finset ℕ).card:ℝ)/θ^2)*X.primeCounting at full
  change (B:ℝ)*mass U ≤ (6*(({4}:Finset ℕ).card:ℝ)/(1/2)^2)*X.primeCounting at nbound
  norm_num [Nat.card_Icc] at full nbound
  have ar := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α:=ℝ) A)
  have br := mul_le_mul_of_nonneg_left neg (Nat.cast_nonneg (α:=ℝ) B)
  have sum := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count : ((scarce X ((1-ε)*L)).card:ℝ) ≤ ((A+B:ℕ):ℝ)) (show 0 ≤ L by linarith)
  push_cast at sum
  change ((scarce X ((1-ε)*L)).card:ℝ)*L ≤ _
  calc
    _ ≤ 2*(24/θ^2*(X.primeCounting:ℝ))+4*(24*X.primeCounting) := by
      linarith only [sum,ar,br,full,nbound]
    _ = _ := by ring

end
end SierpinskiEgyptianFractionConjecture.FixedFirst

#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.prime_exception_bound
