import HosoyaPrimeInputRankMass
import HosoyaPrimeInputFiniteSieve

/-! Bounded shared-factor means on prime samples, uniform in both the
offset and the polynomial within fixed degree and height bounds. -/
namespace Arxiv.«2211.10788».PolynomialEscape.PrimeInputs
open Finset Polynomial Filter Real CunninghamChain CunninghamChain.PrivateFactors

theorem cutoff_size : ∀ᶠ x : ℕ in atTop, 1<sampleCut x ∧ sampleCut x≤x ∧ x+1 ≤ sampleCut x^17 := by
  have top : Tendsto sampleCut atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [top.eventually_ge_atTop 2,eventually_ge_atTop 2] with x hy hx
  have small : sampleCut x ≤ x := by
    have fl := Nat.floor_le (rpow_nonneg (Nat.cast_nonneg x : (0:ℝ)≤x) (1/8:ℝ))
    exact_mod_cast fl.trans (rpow_le_self_of_one_le (by exact_mod_cast (by omega : 1≤x)) (by norm_num))
  have floor := Nat.lt_floor_add_one ((x:ℝ)^(1/8:ℝ))
  change _ < ((sampleCut x:ℕ):ℝ)+1 at floor
  have power : ((x:ℝ)^(1/8:ℝ))^8=(x:ℝ) := by rw [←rpow_mul_natCast (by positivity)];norm_num
  have bound : x ≤ (sampleCut x+1)^8 := by
    have h := pow_le_pow_left₀ (rpow_nonneg (by positivity) _) floor.le 8
    rw [power] at h
    exact_mod_cast h
  have size : x ≤ sampleCut x^16 := by
    apply bound.trans
    rw [show 16=2*8 by decide,pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.sub_add_cancel hy] : sampleCut x+1 ≤ sampleCut x^2) _
  refine ⟨hy,small,?_⟩
  rw [pow_succ]
  have pos : 0<sampleCut x^16 := by positivity
  nlinarith [Nat.mul_le_mul_left (sampleCut x^16) hy]

theorem uniform_mean_of_bv (bv : PrimeSeedSieve.BombieriVinogradov) (A D B d : ℕ) (dp : 0<d) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ x : ℕ in atTop, ∀ (f : ℤ[X]) (r : ℕ), f.natDegree≤D →
      (∀ q : ℕ,q.Prime → B≤q → f.map (Int.castRingHom (ZMod q))≠0) →
      (∀ p∈x.primesLE,(f.eval (p:ℤ)).natAbs ≤ sampleCut x^A) →
      ∑ p∈x.primesLE,((sharedPrimes f r d p).card:ℝ) ≤ C*x.primeCounting := by
  obtain ⟨K,⟨hk,tail⟩⟩ := ((eventually_ge_atTop (max B 64)).and reciprocal_totient_tail).exists
  let L : ℝ := (2*exp 4)*(40*(2+log K)/K)
  have bigK : 64≤K := (le_max_right ..).trans hk
  have sq : K≤K^2 := by nlinarith
  have big : 5<K^2 := by omega
  have BK : B≤K^2 := ((le_max_left ..).trans hk).trans sq
  have lp : 0≤L := by
    have lg := log_nonneg (by exact_mod_cast (by omega : 1≤K) : (1:ℝ)≤K)
    dsimp [L];positivity
  refine ⟨((K^2:ℕ):ℝ)+A+D*((d:ℝ)+1)*(L+2),by positivity,?_⟩
  filter_upwards [cutoff_size,discrepancy_small bv] with x hc he
  intro f r deg good height
  exact finite_mean f x (sampleCut x) (K^2) A D r d hc.1 hc.2.1 big dp deg
    (fun q qp lo => good q qp (BK.trans lo)) height L tail he

theorem polynomial_mean_of_bv (bv : PrimeSeedSieve.BombieriVinogradov)
    (f : ℤ[X]) (fn : f≠0) (d : ℕ) (dp : 0<d) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ x : ℕ in atTop, ∀ r : ℕ,
      ∑ p∈x.primesLE,((sharedPrimes f r d p).card:ℝ) ≤ C*x.primeCounting := by
  obtain ⟨A,sz⟩ := polynomial_size f
  obtain ⟨C,cp,bound⟩ := uniform_mean_of_bv bv (17*A) f.natDegree (f.leadingCoeff.natAbs+1) d dp
  refine ⟨C,cp,?_⟩
  filter_upwards [bound,cutoff_size,eventually_ge_atTop 2] with x b h hx r
  apply b f r le_rfl
  · intro q qp lo zero
    have eq := congrArg (fun h : (ZMod q)[X] => h.coeff f.natDegree) zero
    have cast : (f.leadingCoeff:ZMod q)=0 := by simpa [coeff_map,coeff_natDegree] using eq
    have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp cast
    exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr fn)) lo) (Int.natCast_dvd.mp dv)
  · intro p hp
    have v := sz (x+1) p (by omega) (by have := (Nat.mem_primesLE.mp hp).1;omega)
    rw [pow_mul]
    exact v.trans (Nat.pow_le_pow_left h.2.2 _)

#print axioms uniform_mean_of_bv
#print axioms polynomial_mean_of_bv
end Arxiv.«2211.10788».PolynomialEscape.PrimeInputs
