import HosoyaJointPrimeResidues

/-! Passage from a simultaneous finite sieve estimate to a bound for the limiting mass. -/
namespace Arxiv.«2211.10788».JointPrimeGcd
open Finset Filter Topology Real IndexDivisors PrimeGcdAtoms ShiftedGcdLaw ShiftedPrimeTails
open CunninghamChain.PrimeSeedSieve
open scoped Classical
noncomputable section

def weight (F : Finset Test) := ∑ t∈F,(t.d+1)

def noise (t : Test) : ℕ → ℝ := fun x =>
  ((t.d:ℝ)+1)*((distributionError x:ℝ)/(x.primeCounting:ℝ)) +
    noiseConstant t.d*(((x:ℝ)+1)/(mesh x:ℝ)/x.primeCounting)

theorem noise_limit (bv : BombieriVinogradov) (t : Test) : Tendsto (noise t) atTop (𝓝 0) := by
  unfold noise
  simpa only [mul_zero,add_zero] using
    (((distributionError_limit bv).const_mul ((t.d:ℝ)+1)).add (mesh_error.const_mul (noiseConstant t.d)))

theorem normalized_tail :
    ∀ᶠ K : ℕ in atTop,∀ t : Test,0<t.d → ∀ᶠ x : ℕ in atTop,
    (tailCount x t.c t.r t.d (K^2):ℝ)/x.primeCounting ≤ ((t.d:ℝ)+1)*rankTail K+noise t x := by
  filter_upwards [tail_estimate] with K est
  intro t dp
  filter_upwards [mesh_top.eventually_ge_atTop 64,eventually_ge_atTop t.c,eventually_ge_atTop (t.r*t.r),
    eventually_ge_atTop 2] with x sz hc hr hx
  have h := est x t.c t.r t.d hc (Nat.le_sqrt.mpr hr) dp sz
  have pp : 0<(x.primeCounting:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun e => by have := Nat.primeCounting_eq_zero_iff.mp e;omega)
  apply (div_le_div_of_nonneg_right h pp.le).trans_eq
  unfold noise
  field_simp [pp.ne'];ring

theorem classes_density_upper (bv : BombieriVinogradov) :
    ∀ᶠ K : ℕ in atTop,∀ (F : Finset Test) {A a : ℕ}, good F → 0<A → A∣Nat.fib A → a<A →
      a.Coprime A → (∀ t∈F,t.k^2∣A) → localHit F A a →
      ((classes F A a (K^2)).card:ℝ)/(A*roughProduct A (K^2)).totient ≤ mass F+(weight F:ℝ)*rankTail K := by
  filter_upwards [normalized_tail] with K tail
  intro F A a ok ap ret lt au pad loc
  let B := K^2
  let M := A*roughProduct A B
  let S := classes F A a B
  have mp : 0<M := Nat.mul_pos ap (roughProduct_pos ..)
  have z : Tendsto (fun x => ∑ t∈F,noise t x) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum F (fun t _ => noise_limit bv t)
  have lim := ((mass_limit bv F ok).add (tendsto_const_nhds (x:=(weight F:ℝ)*rankTail K))).add z
  rw [add_zero] at lim
  apply le_of_tendsto_of_tendsto (residue_frequency bv mp S (classes_reduced F ap au)) lim
  have all := (eventually_all_finset F).mpr (fun t ht => tail t (ok t ht).1)
  filter_upwards [all] with x bounds
  have h := Nat.cast_le (α:=ℝ).mpr (classes_count F ok ap ret lt au pad loc B x)
  push_cast at h
  have count := div_le_div_of_nonneg_right h (show 0≤(x.primeCounting:ℝ) by positivity)
  rw [add_div,sum_div] at count
  have hs := sum_le_sum (fun t ht => bounds t ht)
  rw [sum_add_distrib,←sum_mul] at hs
  change ((inClasses x M S).card:ℝ)/x.primeCounting ≤ frequency F x+(weight F:ℝ)*rankTail K+∑ t∈F,noise t x
  unfold frequency weight
  push_cast
  rw [add_assoc]
  exact count.trans (add_le_add (le_refl _) hs)

#print axioms normalized_tail
#print axioms classes_density_upper
end
end Arxiv.«2211.10788».JointPrimeGcd
