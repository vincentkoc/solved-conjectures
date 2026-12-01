import Erdos478IntrinsicRepeatRate
import Erdos478RepairableFactorialSamples
import Erdos478ArithmeticPairMass

/-! Fractions of uniform subsets from the exact positive factorial
interval. Each failure permits the deletions to depend on the sample. -/
open Finset Filter
open scoped Classical
namespace Erdos478.SampledRepeats
open IndexRestrictions FiberLogSurvival

noncomputable def canonicalScale (p h : ℕ) : ℝ :=
  Real.sqrt (factorialMass p)*((h : ℝ)/((p-1:ℕ):ℝ))

theorem factorial_repair_fraction (p r h : ℕ) :
    fractionIn (Ico 1 p) (fun J ↦ ∃ R⊆J,(J\R).card≤r ∧ Set.InjOn (fun j : ℕ ↦ j.factorial%p) (R : Set ℕ)) h=
    layerFailure p h (r+1) := by
  have eq : (fun J : Finset ℕ ↦ ∃ R⊆J,(J\R).card≤r ∧ Set.InjOn (fun j : ℕ ↦ j.factorial%p) (R : Set ℕ))=deficient p (r+1) :=
    funext fun J ↦ propext ((repairable_iff J _ r).trans (factorial_failure_iff p r J).symm)
  rw [eq]
  simp only [fractionIn,layerFailure,Nat.card_Ico]

theorem canonical_repeat_tail (p r h : ℕ) (ph : 0<h) (fits : h≤p-1) (mass : 0<factorialMass p)
    {c : ℝ} (pc : 0<c) (lc : c<1) (limit : (r:ℝ)≤c*canonicalScale p h) :
    layerFailure p h (r+1)≤Real.exp 1*(1+canonicalScale p h)^2*Real.exp (-(rate c*canonicalScale p h)) := by
  let f (j : ℕ) := j.factorial%p
  have eq : (fun J : Finset ℕ ↦ repeats J f≤r)=deficient p (r+1) :=
    funext fun J ↦ propext (factorial_failure_iff p r J).symm
  have scale : timeScale (Ico 1 p) f h=canonicalScale p h := by simp only [timeScale,canonicalScale,factorialMass,sampleMass,Nat.card_Ico,f]
  have tail := intrinsic_repeat_tail (Ico 1 p) f r h ph (by simpa only [Nat.card_Ico] using fits) mass pc lc (scale ▸ limit)
  rw [eq,scale] at tail
  simpa only [fractionIn,Nat.card_Ico,layerFailure] using tail

theorem uniform_factorial_rate {c A : ℝ} (pc : 0<c) (lc : c<1) (pA : 0<A) (lt : A<rate c) :
    ∃ T : ℝ,0<T ∧ ∀ (p r h : ℕ) (s : ℝ), h≤p-1 → T≤s → s≤canonicalScale p h → (r:ℝ)≤c*s →
      layerFailure p h (r+1)≤Real.exp (-(A*s)) := by
  obtain ⟨u,above⟩ := eventually_atTop.1 (absorb_prefactor lt)
  refine ⟨max 1 u,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro p r h s fits high inside del
  have pos : 0<canonicalScale p h := (lt_of_lt_of_le zero_lt_one (le_max_left 1 u)).trans_le (high.trans inside)
  have ph : 0<h := by
    by_contra! z
    have : h=0 := by omega
    simp [canonicalScale,this] at pos
  have mass : 0<factorialMass p := by
    by_contra! z
    have : factorialMass p=0 := by omega
    simp [canonicalScale,this] at pos
  have b := canonical_repeat_tail p r h ph fits mass pc lc (del.trans (mul_le_mul_of_nonneg_left inside pc.le))
  exact (b.trans (above _ ((le_max_right ..).trans (high.trans inside)))).trans
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left inside pA.le)))

end Erdos478.SampledRepeats

#print axioms Erdos478.SampledRepeats.factorial_repair_fraction
#print axioms Erdos478.SampledRepeats.uniform_factorial_rate
