import Green40SupportingClassDensities
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Partial sums of powers of binary ball volumes with harmonic weights -/

open Filter Finset Topology Asymptotics Green40BallVolumeGrowth Green40SupportingClassDensities
open scoped Classical

namespace Green40HarmonicVolumeMoments

theorem volume_equiv (R : ℕ) :
    (fun n : ℕ => (vol R n : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ)^R/R.factorial) := by
  let a := fun n : ℕ => (n : ℝ)^R/R.factorial
  have nz : ∀ᶠ n in atTop, a n ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    dsimp [a]
    positivity
  have ls := (isEquivalent_iff_tendsto_one nz).mp (isEquivalent_choose R)
  have shift : (fun n : ℕ => ((n+R : ℕ) : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ)) := by
    apply IsEquivalent.symm
    apply isEquivalent_of_tendsto_one
    change Tendsto (fun n : ℕ => (n : ℝ)/((n+R : ℕ) : ℝ)) atTop (𝓝 1)
    simpa only [Nat.cast_add] using tendsto_natCast_div_add_atTop (R : ℝ)
  have up : (fun n : ℕ => ((n+R).choose R : ℝ)) ~[atTop] a :=
    ((isEquivalent_choose R).comp_tendsto (tendsto_add_atTop_nat R)).trans
      ((shift.pow R).div (IsEquivalent.refl (u:=fun _ : ℕ => (R.factorial : ℝ))))
  apply isEquivalent_of_tendsto_one
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ls ((isEquivalent_iff_tendsto_one nz).mp up)
  · intro n
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (volume_sandwich R n).1) (by dsimp [a]; positivity)
  · intro n
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (volume_sandwich R n).2) (by dsimp [a]; positivity)

private theorem cumulative_equiv {f g : ℕ → ℝ} (h : f ~[atTop] g) (pos : 0 ≤ g)
    (up : Tendsto (fun n => ∑ i ∈ range n, g i) atTop atTop) :
    (fun n => ∑ i ∈ range n, f i) ~[atTop] (fun n => ∑ i ∈ range n, g i) := by
  simpa only [IsEquivalent,Pi.sub_def,Finset.sum_sub_distrib] using h.isLittleO.sum_range pos up

private theorem binomial_prefix (q N : ℕ) :
    (∑ i ∈ range N, (i.choose q : ℝ)) = N.choose (q+1) := by
  induction N with
  | zero => simp
  | succ N ih => simp only [Finset.sum_range_succ,ih,Nat.choose_succ_succ,Nat.cast_add]; ring

noncomputable def volumePrefix (R m N : ℕ) : ℝ := ∑ i ∈ range N, (vol R i : ℝ)^m/i

theorem prefix_equiv {R m : ℕ} (hr : 0 < R) (hm : 0 < m) :
    (volumePrefix R m) ~[atTop] (fun N : ℕ => (N : ℝ)^(R*m)/((R*m : ℕ)*(R.factorial : ℝ)^m)) := by
  obtain ⟨q,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hr hm).ne'
  let K : ℝ := q.factorial/(R.factorial : ℝ)^m
  let ref := fun n : ℕ => K*(n.choose q : ℝ)
  let a := fun n : ℕ => (n : ℝ)^q/(R.factorial : ℝ)^m
  have fac : (R.factorial : ℝ) ≠ 0 := by positivity
  have qfac : (q.factorial : ℝ) ≠ 0 := by positivity
  have b : ref ~[atTop] a := by
    have w := (IsEquivalent.refl (u:=fun _ : ℕ => K)).mul (isEquivalent_choose q)
    apply w.trans_eventuallyEq
    filter_upwards with n
    change K*((n : ℝ)^q/q.factorial) = a n
    dsimp [K,a]
    field_simp
  have h : (fun n : ℕ => (vol R n : ℝ)^m/n) ~[atTop] a := by
    have w := ((volume_equiv R).pow m).div (IsEquivalent.refl (u:=fun n : ℕ => (n : ℝ)))
    apply w.trans_eventuallyEq
    filter_upwards [eventually_ge_atTop 1] with n hn
    change ((n : ℝ)^R/R.factorial)^m/n = a n
    dsimp [a]
    rw [div_pow,←pow_mul,eq,pow_succ]
    have nz : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have ident (n : ℕ) : ∑ i ∈ range n, ref i = K*(n.choose (q+1) : ℝ) := by
    simp only [ref,←mul_sum,binomial_prefix]
  have kpos : 0 < K := by dsimp [K]; positivity
  have refup : Tendsto (fun n => ∑ i ∈ range n, ref i) atTop atTop := by
    simp_rw [ident]
    apply Filter.Tendsto.const_mul_atTop kpos
    apply (isEquivalent_choose (q+1)).symm.tendsto_atTop
    exact (tendsto_pow_atTop (by omega : q+1≠0)).comp tendsto_natCast_atTop_atTop |>.atTop_div_const (by positivity)
  apply (cumulative_equiv (h.trans b.symm) (fun i => mul_nonneg kpos.le (Nat.cast_nonneg _)) refup).trans
  simp_rw [ident]
  apply ((IsEquivalent.refl (u:=fun _ : ℕ => K)).mul (isEquivalent_choose (q+1))).trans_eventuallyEq
  filter_upwards with n
  change K*((n : ℝ)^(q+1)/(q+1).factorial) = _
  dsimp [K]
  rw [eq,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
  field_simp

#print axioms volume_equiv
#print axioms prefix_equiv
end Green40HarmonicVolumeMoments
