import ThetaTernaryResidualProfile
import ThetaPrimeMarkTransfer

/-! Joint global and ternary periodic approximation for one-Lipschitz functions
of the original centered theta residual. -/
namespace Arxiv.«2501.03234».ThetaTernaryLipschitzModels
open Finset Filter Real ThetaTernaryDeletion ThetaTernaryWindows ThetaTernarySummandApproximation
open ThetaTernaryErrorBudget ThetaFivePrimeMoment ThetaCalibratedCone ThetaCharacterPrimeMeans ThetaPrimeLaw
open ThetaPeriodMeans ThetaTernaryResidualProfile ThetaTernaryPeriodicBias ThetaNaturalPrimeMeans
noncomputable section
local instance (k : ℕ) : NeZero k.factorial := ⟨(Nat.factorial_pos k).ne'⟩

theorem models {e : ℕ} (he : 32≤e) (h48 : e≤48) (hk : Kernel e) {β θ b C : ℝ}
    (hβ : (e:ℝ)/64<β) (hθ : β<θ) (htop : θ<1) (ord : ThetaLocalPrimeCounts.Ordinary β)
    (hb : 0<b) (hC : 0<C) (h₃ : ThetaAlmostEqualPrimeTriples.Ordinary θ 3 b)
    (h₅ : FivePrimeUpper θ C) (hAP : OrdinaryResidues θ)
    (φ : ℝ → ℝ) (hφ : ∀ x y,|φ x-φ y|≤|x-y|) {η : ℝ} (hη : 0<η) :
    ∃ k : ℕ,∃ g : ℕ → ℝ, OnMod k.factorial g ∧
      (∀ᶠ X : ℕ in atTop,|primeMean (fun p => φ (residual p)) X-primeMean (fun p => φ (g p)) X|≤η) ∧
      ∀ᶠ n : ℕ in atTop,Odd n →
        |summand θ n (fun p => φ (residual p))-image k.factorial (fun p => φ (g p)) n|≤2*η := by
  obtain ⟨T,V,hglob,h⟩ := ThetaPrimeSummandPrediction.centered_joint he h48 hk hβ hθ htop ord
    (show 0<(η*b)^2/C by positivity) (sq_pos_of_pos hη)
  let g := residualModel T V
  have hs (A : Finset ℕ) : (∑ p∈A,(φ (residual p)-φ (g p))^2)≤∑ p∈A,(residual p-g p)^2 :=
    sum_le_sum (fun p _ => sq_le_sq.mpr (hφ (residual p) (g p)))
  have hper := residualModel_periodic T V
  refine ⟨T,g,hper,?_,?_⟩
  · have hh := ThetaPrimeMarkTransfer.global (f:=fun p => φ (residual p)) (g:=fun p => φ (g p))
      (w:=fun _ => (1:ℝ)) hη (by intros;norm_num) (by
        filter_upwards [hglob] with X hx;exact (hs _).trans hx)
    simpa only [one_mul] using hh
  · let v := fun p => φ (g p)
    have hv : (fun p => v (p%T.factorial))=v := funext (fun p => congrArg φ (hper p))
    filter_upwards [h,h₃,h₅,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop 1,hAP T v η hη]
      with n hn h₃ h₅ hn₁ hr hodd
    have hL : 0<width n := by unfold width;linarith only [log_nonneg hn₁]
    have hR := rpow_pos_of_pos (show 0<(n:ℝ) by linarith) θ
    have he := (mul_le_mul_of_nonneg_right (hs (window n θ)) hL.le).trans hn
    have hh := ThetaTernarySummandApproximation.mean (window n θ) n (fun p => φ (residual p)) v
      hR hL hb hC hη.le (h₃ hodd) (h₅ hodd) (by simpa only [div_mul_eq_mul_div] using he)
    let N := (triples (window n θ) (window n θ) (window n θ) n).card
    have hnrm : |summand θ n (fun p => φ (residual p))-summand θ n v|≤η := by
      change |_/((N:ℕ):ℝ)-_/((N:ℕ):ℝ)|≤η
      by_cases hz : N=0
      · simp only [hz,Nat.cast_zero,div_zero,sub_self,abs_zero];exact hη.le
      · have hp : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
        rw [←sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
        exact hh
    have hc := hr hodd
    rw [hv] at hc
    exact (abs_sub_le _ (summand θ n v) _).trans (by linarith only [hnrm,hc])

#print axioms models
end
end Arxiv.«2501.03234».ThetaTernaryLipschitzModels
