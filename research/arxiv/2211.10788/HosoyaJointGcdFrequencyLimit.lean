import HosoyaJointPrimeSamples

/-! Relative density of simultaneous gcd events at ordinary prime inputs,
obtained by finite periodic approximation. -/
namespace Arxiv.«2211.10788».JointPrimeGcd
open Finset Filter Topology ShiftedGcdLaw CunninghamChain.PrimeSeedSieve
open scoped Classical
noncomputable section

theorem local_frequency (bv : BombieriVinogradov) (F : Finset Test) {A : ℕ} (ap : 0<A) :
    ∃ z : ℝ,Tendsto (fun x : ℕ => ((localSeeds F A x).card:ℝ)/x.primeCounting) atTop (𝓝 z) := by
  let M := period A
  have mp : 0<M := period_pos ap
  let f := fun p : ℕ => if localHit F A p then 1 else 0
  have per : Function.Periodic (localHit F A) M := by
    intro n
    apply propext
    change (∀ t∈F,clipped A t.c t.r t.d (n+period A)=t.k) ↔ _
    simp only [clipped_periodic ap _ _ _ n,localHit]
  have obs (x : ℕ) : empirical x (fun p => f (p%M)) 1=((localSeeds F A x).card:ℝ)/x.primeCounting := by
    simp [empirical,histogram_val,localSeeds,f,per.map_mod_nat,Nat.primesLE_card_eq_primeCounting]
  refine ⟨residueLaw M f 1,Metric.tendsto_nhds.mpr ?_⟩
  intro ε ep
  have lim := (fixed_discrepancy bv mp).const_mul (2*(M.totient:ℝ))
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_lt_const ep,eventually_ge_atTop 2] with x small big
  have xp : x.primeCounting≠0 := fun h => by have := Nat.primeCounting_eq_zero_iff.mp h;omega
  have coord := (lp.norm_apply_le_norm (p:=1) (by norm_num)
    (empirical x (fun p => f (p%M))-residueLaw M f) 1).trans (histogram_residue_bound x M mp xp f)
  change ‖empirical x (fun p => f (p%M)) 1-residueLaw M f 1‖≤_ at coord
  rw [obs] at coord
  rw [dist_eq_norm]
  exact coord.trans_lt (by simpa only [←mul_div_assoc] using small)

theorem clip_distance (F : Finset Test) (j x : ℕ) (pad : ∀ t∈F,t.k∣j.factorial) :
    dist (frequency F x) (((localSeeds F j.factorial x).card:ℝ)/x.primeCounting) ≤
      ∑ t∈F,((mismatches x j t.c t.r t.d).card:ℝ)/x.primeCounting := by
  obtain ⟨lo,hi⟩ := sample_clipping F j x pad
  have nn : 0≤(x.primeCounting:ℝ) := by positivity
  have low := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr lo) nn
  have upper := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr hi) nn
  push_cast at upper
  rw [add_div,sum_div] at upper
  rw [frequency,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr low)]
  linarith only [upper]

def mass (F : Finset Test) : ℝ := limUnder atTop (frequency F)

theorem mass_limit (bv : BombieriVinogradov) (F : Finset Test) (ok : good F) :
    Tendsto (frequency F) atTop (𝓝 (mass F)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  have pos : 0<ε/4 := by positivity
  obtain ⟨J,loss⟩ := joint_clip_error bv F ok pos
  let j := max J (F.sup Test.k)
  have pad (t : Test) (ht : t∈F) : t.k∣j.factorial :=
    Nat.dvd_factorial (ok t ht).2 ((le_sup (f:=Test.k) ht).trans (le_max_right ..))
  obtain ⟨z,conv⟩ := local_frequency bv F (Nat.factorial_pos j)
  have close : ∀ᶠ x : ℕ in atTop,dist (frequency F x) z<ε/2 := by
    filter_upwards [loss,Metric.tendsto_nhds.mp conv (ε/4) pos] with x bound near
    have h := (clip_distance F j x pad).trans_lt (bound j (le_max_left ..))
    linarith only [dist_triangle (frequency F x) (((localSeeds F j.factorial x).card:ℝ)/x.primeCounting) z,h,near]
  obtain ⟨N,h⟩ := eventually_atTop.mp close
  exact ⟨N, fun a ha b hb => by linarith only [dist_triangle_right (frequency F a) (frequency F b) z,h a ha,h b hb]⟩

#print axioms local_frequency
#print axioms mass_limit
end
end Arxiv.«2211.10788».JointPrimeGcd
