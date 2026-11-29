import Green33RecoveryGeometry
import Green33RecoveryRate

/-! Vanishing information rate and sharp exponential rarity of nearly full lifts. -/
open Finset Filter Green33TranslateOverlap
open scoped BigOperators Topology Pointwise
namespace Green33LiftRecovery
variable {ι : Type*} {l : Filter ι}

private theorem eventually_positive (n : ι → ℕ+) (T : ∀ i,Finset (ZMod (n i)))
    (crit : Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2))) :
    ∀ᶠ i in l,0<(T i).card := by
  filter_upwards [crit.eventually (lt_mem_nhds (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)))] with i hi
  by_contra! h
  have z : (T i).card=0 := by omega
  simp [z] at hi

/-- Even independent shifts of individual points have only subexponentially
many assignments that retain coverage up to a vanishing fraction of holes. -/
theorem point_entropy (n m : ι → ℕ+) (T : ∀ i,Finset (ZMod (n i)))
    (π : ∀ i,ZMod (n i) →+ ZMod (m i)) (onto : ∀ i,Function.Surjective (π i))
    (K : ℕ) (degree : ∀ i,Fintype.card (π i).ker=K) (h : ι → ℕ)
    (grow : Tendsto (fun i => (n i).val) l atTop)
    (crit : Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2)))
    (dense : Tendsto (fun i => ((T i+T i).card : ℝ)/(n i : ℝ)) l (𝓝 1))
    (err : Tendsto (fun i => (h i : ℝ)/(n i : ℝ)) l (𝓝 0)) :
    Tendsto (fun i => Real.log ((phases (π i) (T i) (h i)).card : ℝ)/(T i).card) l (𝓝 0) := by
  classical
  by_cases empty : IsEmpty ι
  · have := empty
    simp [Subsingleton.elim l ⊥]
  have : Nonempty ι := not_isEmpty_iff.mp empty
  have kg : 1≤K := (degree (Classical.arbitrary ι)) ▸ Fintype.card_pos
  obtain ⟨_,bd,cd,er⟩ := geometric_errors n m T π onto K degree h grow crit dense err
  apply entropy_squeeze _ _ _ _ K (2*K-1) kg (fun i => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) bd cd er
  intro q z zp zu t
  filter_upwards [eventually_positive n T crit] with i ki
  by_cases nonempty : (phases (π i) (T i) (h i)).Nonempty
  · have b := cyclic_entropy_bound (π i) (onto i) (T i) (h i) ki nonempty q zp zu
    simpa only [degree] using b
  · rw [not_nonempty_iff_eq_empty.mp nonempty,card_empty,Nat.cast_zero,Real.log_zero,zero_div]
    have one : (1:ℝ)≤K := by exact_mod_cast kg
    have coeff : 0≤ Real.log (K:ℝ)-Real.log z := sub_nonneg.mpr ((Real.log_nonpos zp.le zu).trans (Real.log_nonneg one))
    have last : 0≤Real.log (1+((K:ℝ)-1)*z) := Real.log_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr one) zp.le])
    have nz : 0≤-Real.log z := neg_nonneg.mpr (Real.log_nonpos zp.le zu)
    positivity

/-- Probability under a uniform independent kernel choice for each input point. -/
noncomputable def pointProbability {n m : ℕ+} (π : ZMod n →+ ZMod m) (T : Finset (ZMod n)) (h : ℕ) : ℝ :=
  ((phases π T h).card : ℝ)/(Fintype.card π.ker : ℝ)^T.card

theorem point_probability_rate (n m : ι → ℕ+) (T : ∀ i,Finset (ZMod (n i)))
    (π : ∀ i,ZMod (n i) →+ ZMod (m i)) (onto : ∀ i,Function.Surjective (π i))
    (K : ℕ) (degree : ∀ i,Fintype.card (π i).ker=K) (h : ι → ℕ)
    (grow : Tendsto (fun i => (n i).val) l atTop)
    (crit : Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2)))
    (dense : Tendsto (fun i => ((T i+T i).card : ℝ)/(n i : ℝ)) l (𝓝 1))
    (err : Tendsto (fun i => (h i : ℝ)/(n i : ℝ)) l (𝓝 0))
    (possible : ∀ᶠ i in l,(phases (π i) (T i) (h i)).Nonempty) :
    Tendsto (fun i => Real.log (pointProbability (π i) (T i) (h i))/(T i).card) l (𝓝 (-Real.log K)) := by
  have rate := (point_entropy n m T π onto K degree h grow crit dense err).sub_const (Real.log K)
  rw [zero_sub] at rate
  apply rate.congr'
  filter_upwards [possible,eventually_positive n T crit] with i yes ki
  have pos : (0:ℝ)<(phases (π i) (T i) (h i)).card := by exact_mod_cast card_pos.mpr yes
  have nz : (0:ℝ)<(T i).card := by exact_mod_cast ki
  rw [pointProbability,Real.log_div (ne_of_gt pos) (by positivity),Real.log_pow,degree]
  field_simp
#print axioms point_entropy
#print axioms point_probability_rate
end Green33LiftRecovery
