import HosoyaSignedGcdApproximation

/-! The simultaneous signed gcd event has an ordinary relative prime density. -/
namespace Arxiv.«2211.10788».SignedPrimeGcd
open Finset Filter Topology SignedPrimeTails IndexDivisors CunninghamChain.PrimeSeedSieve
open scoped Classical
noncomputable section

def approximation (F : Finset Test) (K A : ℕ) := bandModulus (max A (max (K^2) (F.sup (fun t => t.k^2))))

theorem approximation_spec (F : Finset Test) (ok : good F) (K : ℕ) {A : ℕ} (ap : 0<A) :
    let M := approximation F K A
    0<M ∧ M∣Nat.fib M ∧ A∣M ∧ (∀ t∈F,t.k^2∣M) ∧ (∀ q : ℕ,q.Prime → q<K^2 → q∣M) := by
  let H := max A (max (K^2) (F.sup (fun t => t.k^2)))
  have dv (z : ℕ) (pos : 0<z) (le : z≤H) : z∣approximation F K A := Nat.dvd_factorial pos (show z≤2*(H+2) by omega)
  exact ⟨Nat.factorial_pos _,even_factorial_dvd_fib _,dv A ap (le_max_left ..),
    fun t ht => dv _ (pow_pos (ok t ht).2 _) ((le_sup (f:=fun t : Test => t.k^2) ht).trans ((le_max_right ..).trans (le_max_right ..))),
    fun q pr h => dv _ pr.pos (h.le.trans ((le_max_left ..).trans (le_max_right ..)))⟩

theorem family_error (bv : BombieriVinogradov) (F : Finset Test) (ok : good F) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ K : ℕ in atTop,∀ᶠ x : ℕ in atTop,(∑ t∈F,(loss x (K^2) t:ℝ)/x.primeCounting)<ε := by
  induction F using Finset.induction_on generalizing ε with
  | empty => simp [ep]
  | @insert t F no ih =>
    have valid : good F := fun i hi => ok i (mem_insert_of_mem hi)
    have top := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
    have const : Tendsto (fun x : ℕ => ((t.c.natAbs:ℝ)+1)/x.primeCounting) atTop (𝓝 0) := tendsto_const_nhds.div_atTop top
    have qt : 0<ε/4 := by positivity
    filter_upwards [ih valid (half_pos ep),SignedPrimeTails.uniform_tail_of_bv bv t.c t.b t.d (ok t (mem_insert_self ..)).1 qt] with K old one
    filter_upwards [old,one,const.eventually_lt_const qt] with x h g k
    rw [sum_insert no,loss,Nat.cast_add,Nat.cast_add,Nat.cast_one,add_div]
    linarith only [h,g,k]

theorem clip_distance (F : Finset Test) (ok : good F) {A B : ℕ} (x : ℕ)
    (pad : ∀ t∈F,t.k^2∣A) (small : ∀ q : ℕ,q.Prime → q<B → q∣A) :
    dist (frequency F x) (((localSeeds F A x).card:ℝ)/x.primeCounting) ≤
      ∑ t∈F,(loss x B t:ℝ)/x.primeCounting := by
  obtain ⟨lo,hi⟩ := sample_bounds F ok x pad small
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
  obtain ⟨K,loss⟩ := (family_error bv F ok pos).exists
  let M := approximation F K 1
  obtain ⟨mp,ret,_,pad,small⟩ := approximation_spec F ok K (A:=1) (by decide)
  obtain ⟨z,conv⟩ := local_frequency bv F mp ret
  have close : ∀ᶠ x : ℕ in atTop,dist (frequency F x) z<ε/2 := by
    filter_upwards [loss,Metric.tendsto_nhds.mp conv (ε/4) pos] with x bound near
    have h := (clip_distance F ok x pad small).trans_lt bound
    linarith only [dist_triangle (frequency F x) (((localSeeds F M x).card:ℝ)/x.primeCounting) z,h,near]
  obtain ⟨N,h⟩ := eventually_atTop.mp close
  exact ⟨N,fun a ha b hb => by linarith only [dist_triangle_right (frequency F a) (frequency F b) z,h a ha,h b hb]⟩

#print axioms family_error
#print axioms mass_limit
end
end Arxiv.«2211.10788».SignedPrimeGcd
