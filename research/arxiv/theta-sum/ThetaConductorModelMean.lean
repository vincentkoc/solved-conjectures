import ThetaFiniteConductorMean
import ThetaConductorModelCutoff
import ThetaMeanConductorProduct

/-! Exact ordinary mean of the normalized conductor model for the original prime theta variance. -/
namespace Arxiv.«2501.03234».ThetaConductorModelMean
open Finset Filter Topology Real ThetaConductorFactorProduct ThetaConductorTailMeanTransfer
open ThetaConductorDivisibilityMean ThetaConductorDivisibilityFactors ThetaFiniteConductorMean
open ThetaConductorModelCutoff ThetaPrimeConductorProduct ThetaConductorPowerLimits
noncomputable section

def coefficient := (constant/2)*ThetaMeanConductorProduct.productValue

theorem parity (s : Finset OddPrime) : approx s=fun n => constant*(sample 1 s n-sample 2 s n) := by
  funext n
  by_cases ho : Odd n
  · simp [approx,ho,sample,indicator,ho.not_two_dvd_nat,block]
  · have hd := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
    simp [approx,ho,sample,indicator,hd]

theorem finite (s : Finset OddPrime) : Tendsto (mean (approx s)) atTop (𝓝 ((constant/2)*value s)) := by
  have H := ThetaFiniteConductorMean.original s 1 (by decide) (fun _ _ => Nat.coprime_one_left _)
  have V := ThetaFiniteConductorMean.original s 2 (by decide) (fun t _ =>
    (Nat.coprime_primes Nat.prime_two t.property.1).mpr (by have := t.property.2;omega))
  have A := (H.sub V).const_mul constant
  have eq : constant*(1/((1:ℕ):ℝ)*value s-1/((2:ℕ):ℝ)*value s)=constant/2*value s := by push_cast;ring
  rw [←eq,parity]
  apply A.congr (fun n => ?_)
  simp only [mean,←mul_sum,sum_sub_distrib];ring

theorem mean_close {f g : ℕ → ℝ} {E : ℝ} (he : 0≤E) (h : ∀ n,|f n-g n|≤E) (N : ℕ) :
    |mean f N-mean g N|≤E := by
  by_cases hn : N=0
  · simp [mean,hn,he]
  have hN := Nat.cast_pos (α:=ℝ).mpr (Nat.pos_of_ne_zero hn)
  rw [mean,mean,←sub_div,←sum_sub_distrib,abs_div,abs_of_pos hN,div_le_iff₀ hN]
  calc _ ≤ ∑ j∈range N,|f j-g j| := abs_sum_le_sum_abs _ _
       _ ≤ ∑ _∈range N,E := sum_le_sum (fun i _ => h i)
       _ = _ := by simp [mul_comm]

theorem original : Tendsto (mean model) atTop (𝓝 coefficient) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have δ : 0<ε/3 := by positivity
  obtain ⟨Y,hY⟩ := exists_nat_gt (max 1 (16*constant/(ε/3)))
  have one := (le_max_left ..).trans_lt hY
  have c := (le_max_right ..).trans_lt hY
  have h₀ : 0<Y := by exact_mod_cast (zero_lt_one.trans one)
  have e : 16*constant/(Y:ℝ)<ε/3 := (div_lt_iff₀ (Nat.cast_pos.mpr h₀)).mpr (by
    simpa only [mul_comm (Y:ℝ)] using (div_lt_iff₀ δ).mp c)
  let B : Finset OddPrime := (range (Y+1)).subtype (fun t => t.Prime ∧ 3≤t)
  have T : Tendsto (fun s : Finset OddPrime => (constant/2)*value s) atTop (𝓝 coefficient) :=
    ThetaMeanConductorProduct.product.const_mul (constant/2)
  obtain ⟨s,hs,hs'⟩ := ((eventually_ge_atTop B).and (T.eventually (Metric.ball_mem_nhds _ δ))).exists
  have near : ∀ n,|approx s n-model n|≤16*constant/(Y:ℝ) := by
    intro n
    have ⟨a,b⟩ := uniform h₀ s (fun t ht => hs (mem_subtype.mpr (mem_range.mpr (by omega)))) n
    rwa [abs_of_nonneg a]
  have hv : |constant/2*value s-coefficient|<ε/3 := hs'
  filter_upwards [(finite s).eventually (Metric.ball_mem_nhds _ δ)] with n hn
  have hz : |mean (approx s) n-constant/2*value s|<ε/3 := hn
  have hm := mean_close (by have := const_pos;positivity) near n
  rw [abs_sub_comm] at hm
  rw [Real.dist_eq]
  linarith only [abs_sub_le (mean model n) (mean (approx s) n) (constant/2*value s),
    abs_sub_le (mean model n) (constant/2*value s) coefficient,hv,hz,hm,e]

theorem tail : Summable ThetaAllConductorEnergy.energy ∧
    Tendsto (fun Y : ℕ => (Y:ℝ)*∑' i : ℕ,ThetaAllConductorEnergy.energy (Y+i)) atTop (𝓝 coefficient) := by
  have A : 0≤ThetaMeanConductorProduct.productValue := ge_of_tendsto' ThetaMeanConductorProduct.product
    (fun s => prod_nonneg (fun i _ => (ThetaMeanConductorProduct.bounds i).1))
  exact transfer (mul_nonneg (by have := const_pos;positivity) A) original

#print axioms finite
#print axioms original
#print axioms tail
end
end Arxiv.«2501.03234».ThetaConductorModelMean
