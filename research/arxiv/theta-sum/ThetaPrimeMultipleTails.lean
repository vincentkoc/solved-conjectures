import ThetaPrimeDivisibleMass

/-! Prime tails of arbitrary nonnegative conductor masses with a known scaled limit. -/
namespace Arxiv.«2501.03234».ThetaPrimeMultipleTails
open Finset Filter Topology Real ThetaAllConductorEnergy ThetaPrimeAmplitudeLimit ThetaPrimeConductorProduct
open ThetaSelectedPrimeReciprocal ThetaLogTailWindow ThetaNaturalPrimeMeans ThetaPrimeDivisibleMass
noncomputable section

def atPrimes (f : ℕ → ℝ) := selected (fun _ => True) f

theorem relative {f : ℕ → ℝ} {J : ℝ} (H : Tendsto (fun p : ℕ => (p:ℝ)^2*f p) primes (𝓝 J)) :
    Tendsto (fun p => f p/energy p) primes (𝓝 (J/constant)) := by
  have T := H.div ThetaPrimeConductorProduct.original ThetaConductorModelCutoff.const_pos.ne'
  apply T.congr'
  rw [Filter.EventuallyEq,primes,eventually_inf_principal]
  filter_upwards [eventually_gt_atTop (0:ℕ)] with p hp
  intro _
  have ne := (sq_pos_of_pos (Nat.cast_pos (α:=ℝ).mpr hp)).ne'
  exact mul_div_mul_left (f p) (energy p) ne

theorem transfer (hAP : ProgressionMangoldt) {f : ℕ → ℝ} (hf : ∀ n,0≤f n) {J : ℝ}
    (H : Tendsto (fun p : ℕ => (p:ℝ)^2*f p) primes (𝓝 J)) :
    Summable (atPrimes f) ∧ Tendsto (fun Y : ℕ => ((Y:ℝ)*log Y)*total (atPrimes f) Y) atTop (𝓝 J) := by
  have E := ThetaPrimeConductorProduct.progression hAP (m:=1) (a:=0) le_rfl (by decide) (by decide)
  have HE : Tendsto (fun Y : ℕ => ((Y:ℝ)*log Y)*total (atPrimes energy) Y) atTop (𝓝 constant) := by
    simpa only [atPrimes,Nat.mod_one,eq_self,Nat.totient_one,Nat.cast_one,div_one] using E
  have HE0 (n : ℕ) : 0≤atPrimes energy n := by simp only [atPrimes,selected];split <;> simp [ThetaConductorTailMeanTransfer.energy_nonneg]
  have HF0 (n : ℕ) : 0≤atPrimes f n := by simp only [atPrimes,selected];split <;> simp [hf]
  have A (δ : ℝ) (hd : 0<δ) : ∀ᶠ n : ℕ in atTop,|atPrimes f n-J/constant*atPrimes energy n|≤δ*atPrimes energy n := by
    have T := Metric.tendsto_nhds.mp (relative H) δ hd
    rw [primes,eventually_inf_principal] at T
    filter_upwards [T,eventually_ge_atTop (3:ℕ)] with n hn h3
    by_cases hp : n.Prime
    · have ho := hp.odd_of_ne_two (by omega)
      have hE := ThetaAllConductorEnergy.positive ho (by omega)
      have B := hn hp
      rw [Real.dist_eq] at B
      simp only [atPrimes,selected,hp,true_and,if_true]
      have e : f n-J/constant*energy n=(f n/energy n-J/constant)*energy n := by rw [sub_mul,div_mul_cancel₀ _ hE.ne']
      rw [e,abs_mul,abs_of_pos hE]
      exact mul_le_mul_of_nonneg_right B.le hE.le
    · simp [atPrimes,selected,hp]
  have base := summable_selected (P:=fun _ => True) ThetaConductorModelMean.tail.1
  have S : Summable (atPrimes f) := by
    apply Summable.of_norm_bounded_eventually_nat (base.mul_left (J/constant+1))
    filter_upwards [A 1 zero_lt_one] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg (HF0 n)]
    change _≤(J/constant+1)*atPrimes energy n
    linarith only [(abs_le.mp hn).2]
  refine ⟨S,?_⟩
  have T := ThetaWeightedTailComparison.transfer HE0 base S (m:=fun Y : ℕ => (Y:ℝ)*log Y)
    ((eventually_ge_atTop (1:ℕ)).mono fun Y hY => mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hY))) A HE
  rwa [div_mul_cancel₀ _ ThetaConductorModelCutoff.const_pos.ne'] at T

theorem original (hAP : ProgressionMangoldt) :
    Summable (atPrimes multipleMass) ∧
      Tendsto (fun Y : ℕ => ((Y:ℝ)*log Y)*total (atPrimes multipleMass) Y) atTop (𝓝 constantSum) :=
  transfer hAP (fun n => tsum_nonneg (fun _ => ThetaConductorTailMeanTransfer.energy_nonneg _)) ThetaPrimeDivisibleMass.original

#print axioms transfer
#print axioms original
end
end Arxiv.«2501.03234».ThetaPrimeMultipleTails
