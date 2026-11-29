import Erdos478ForecastListDensity

/-! # Uniform ordinary-prime approximation for lists and arbitrary side information -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology FirstCollision GapDensity GapSieve LocalWitness BinaryGap SplittingDensity
open scoped Classical
noncomputable section

/-- One cutoff works simultaneously for all events on the finite count vector. -/
theorem uniform_profile_frequency (pit : DegreeOnePrimeIdealTheorem) {s : Finset ℕ}
    (hs : ∀ l∈s, 2≤l) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ E : (s → ℕ) → Prop,
      |fraction X (realizes s E)-density s E|<ε := by
  let Profile := (i : s) → Fin (i.val+1)
  let clip (a : s → ℕ) : Profile := fun i => ⟨min (a i) i.val,(min_le_right ..).trans_lt (Nat.lt_succ_self _)⟩
  let event (f : Profile → Bool) (a : s → ℕ) := f (clip a)=true
  have one (f : Profile → Bool) : ∀ᶠ X : ℕ in atTop,
      |fraction X (realizes s (event f))-density s (event f)|<ε := by
    have h := density_limit pit s hs (event f) (realizes s (event f)) 0 (fun _ _ _ => Iff.rfl)
    exact (Metric.tendsto_nhds.mp h ε hε).mono (fun _ hx => by simpa only [Real.dist_eq] using hx)
  filter_upwards [eventually_all.mpr one] with X all
  intro E
  let f (u : Profile) := decide (E (fun i => (u i).val))
  have eq (p : ℕ) (hp : p.Prime) : realizes s (event f) p ↔ realizes s E p := by
    change decide (E (fun i => min (endpoints i.val p).card i.val))=true ↔ _
    have bound (i : s) := min_eq_left (all_prime_endpoint_bound (hs i.val i.prop) hp)
    simp only [bound,decide_eq_true_eq,realizes]
  have same := filter_congr (s:=Nat.primesLE X) fun p hp => eq p (Nat.mem_primesLE.mp hp).2
  have frac : fraction X (realizes s (event f))=fraction X (realizes s E) := by simp only [fraction,same]
  have mass := density_congr pit hs hs (event f) E eq
  simpa only [← frac,← mass] using all f

/-- The empirical cutoff is independent of list size, of the forecasts,
and of any oracle choosing one index separately for each prime. -/
theorem list_frequency (pit : DegreeOnePrimeIdealTheorem) {J H : ℕ} (hH : 0<H) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (L : ℕ) (P : Fin L → Forecast) (s : Finset ℕ),
      (∀ l∈s, l.Prime ∧ broad l ∧ 3<l ∧ H≤l ∧ l≤J) →
      fraction X (covered P s)<(∏ l∈s, (1-(l:ℝ)⁻¹))+((L-1:ℕ):ℝ)/H+ε := by
  filter_upwards [uniform_profile_frequency pit (s:=Icc 2 J) (fun _ h => (mem_Icc.mp h).1) hε] with X all
  intro L P s good
  let E (a : Icc 2 J → ℕ) := ∃ i, errors s (P i) (extend (Icc 2 J) a)=0
  have inside (l) (h : l∈s) := And.intro (good l h).1.two_le (good l h).2.2.2.2
  have complete : realizes (Icc 2 J) E=covered P s := by
    funext p
    apply propext
    apply exists_congr
    intro i
    rw [errors_extend (P i) (fun k => (endpoints k p).card) inside]
    rfl
  have h := (abs_lt.mp (all E)).2
  rw [complete] at h
  change fraction X (covered P s)-listLaw J P s<ε at h
  have b := list_law_bound hH P good
  simp only [Fintype.card_fin] at b
  linarith only [h,b]

#print axioms uniform_profile_frequency
#print axioms list_frequency
end
end Erdos478.CollisionPatterns
