import ThetaCentralResidualBudget
import ThetaJointResidualPrediction
import ThetaTernarySummandApproximation

/-! Approximation of a marked prime summand uniformly over all near-central ternary targets. -/
namespace Arxiv.«2501.03234».ThetaPrimeSummandPrediction
open Real Filter Finset ThetaTernaryErrorBudget ThetaTernaryWindows ThetaCalibratedCone
open ThetaCharacterPrimeMeans ThetaLocalPrimeCounts ThetaLocalDyadicReference ThetaPrimeLaw
open ThetaDiagonalConstant ThetaFivePrimeMoment ThetaTernaryDeletion ThetaTernarySummandApproximation
noncomputable section

theorem centered_joint {e : ℕ} (he : 32≤e) (ht : e≤48) (hk : Kernel e) {β θ : ℝ}
    (hβ : (e:ℝ)/64<β) (hθ : β<θ) (htop : θ<1) (ord : Ordinary β) {δ γ : ℝ} (hδ : 0<δ) (hγ : 0<γ) :
    ∃ T V : ℕ, (∀ᶠ X : ℕ in atTop, (∑ p∈Nat.primesLE X,(residual p-residualModel T V p)^2)≤γ*X.primeCounting) ∧
    ∀ᶠ n : ℕ in atTop,
      (∑ p∈window n θ,(residual p-residualModel T V p)^2)*width n ≤ δ*(n:ℝ)^θ := by
  obtain ⟨T,V,hglob,hc⟩ := ThetaJointResidualPrediction.joint he ht hk hβ (hθ.trans htop).le ord
    (show 0<δ/32 by positivity) hγ
  obtain ⟨Y,hY⟩ := eventually_atTop.mp hc
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp ((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1)
  have hb : 0≤β := le_trans (by positivity) hβ.le
  refine ⟨T,V,hglob,?_⟩
  filter_upwards [scales hb hθ htop 0 (show 0<(1:ℝ) by norm_num) (max (max Y 2) Z)] with n hn
  obtain ⟨X,H,hX,hHX,hfit,hH,hw,hV,hcontain⟩ := hn
  have hL : 1≤log (X:ℝ) := hZ X ((le_max_right ..).trans hX)
  have hV₁ : 1≤width X := by unfold width;linarith
  have hlen : (X:ℝ)^β≤H := by
    have h₁ : 1≤(width X)^(8+0) := one_le_pow₀ hV₁
    calc _ = (X:ℝ)^β*1 := (mul_one _).symm
         _ ≤ (X:ℝ)^β*(width X)^(8+0) := mul_le_mul_of_nonneg_left h₁ (rpow_nonneg (Nat.cast_nonneg X) β)
         _ ≤ H := by simpa only [one_mul] using hfit
  have hx := (le_max_right Y 2).trans ((le_max_left ..).trans hX)
  have hxp : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hpos := (rpow_pos_of_pos hxp β).trans_le hlen
  have hM : 0 < mass X H := (div_pos hpos (by positivity)).trans_le (mass_lower hx hHX)
  let f (p : ℕ) := (residual p-residualModel T V p)^2
  have hlocal := hY X ((le_max_left ..).trans ((le_max_left ..).trans hX)) H hHX hlen
  change avg X H f≤δ/32 at hlocal
  have hsum := (div_le_iff₀ hM).mp hlocal
  have hh := hsum.trans (mul_le_mul_of_nonneg_left (ThetaCentralResidualBudget.mass_upper hx) (by positivity))
  rw [←mul_div_assoc] at hh
  have hmoment := (le_div_iff₀ (show 0<log (X:ℝ) by linarith)).mp hh
  have hsub : window n θ ⊆ sample X H := by
    intro p hp
    exact ThetaShortPrimeInterval.mem_primes.mpr ⟨hcontain p hp,
      (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2,trivial⟩
  have hs := sum_le_sum_of_subset_of_nonneg (f:=fun p => f p) hsub (by intros; exact sq_nonneg _)
  have hw' : width n≤4*log X := by unfold width at hw ⊢;linarith only [hw,hL]
  have h₁ := mul_le_mul_of_nonneg_left hw' (show 0≤∑ p∈window n θ,f p from sum_nonneg (fun p _ => sq_nonneg _))
  have h₂ := mul_le_mul_of_nonneg_right hs (show 0≤log (X:ℝ) by linarith)
  change (∑ p∈window n θ,f p)*width n ≤ _
  linarith only [h₁,h₂,hmoment,mul_le_mul_of_nonneg_left hH hδ.le]

theorem joint {e : ℕ} (he : 32≤e) (ht : e≤48) (hk : Kernel e) {β θ b C η : ℝ}
    (hβ : (e:ℝ)/64<β) (hθ : β<θ) (htop : θ<1) (ord : Ordinary β)
    (hb : 0<b) (hC : 0<C) (h₃ : ThetaAlmostEqualPrimeTriples.Ordinary θ 3 b)
    (h₅ : FivePrimeUpper θ C) (hη : 0<η) {γ : ℝ} (hγ : 0<γ) :
    ∃ T V : ℕ, (∀ᶠ X : ℕ in atTop, (∑ p∈Nat.primesLE X,(residual p-residualModel T V p)^2)≤γ*X.primeCounting) ∧
    ∀ᶠ n : ℕ in atTop, Odd n →
      |first (window n θ) n (fun p => (S p:ℝ)/p-log p/2)-
        first (window n θ) n (residualModel T V)| ≤
          η*(triples (window n θ) (window n θ) (window n θ) n).card := by
  obtain ⟨T,V,hglob,h⟩ := centered_joint he ht hk hβ hθ htop ord (show 0<(η*b)^2/C by positivity) hγ
  refine ⟨T,V,hglob,?_⟩
  filter_upwards [h,h₃,h₅,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop 1]
    with n hn h₃ h₅ hn₁ hodd
  have hL : 0<width n := by unfold width;linarith only [log_nonneg hn₁]
  have hR := rpow_pos_of_pos (show 0<(n:ℝ) by linarith) θ
  apply mean _ _ _ _ hR hL hb hC hη.le (h₃ hodd) (h₅ hodd)
  simpa only [ThetaCharacterPrimeMeans.residual,div_mul_eq_mul_div] using hn

theorem original {e : ℕ} (he : 32≤e) (ht : e≤48) (hk : Kernel e) {β θ b C η : ℝ}
    (hβ : (e:ℝ)/64<β) (hθ : β<θ) (htop : θ<1) (ord : Ordinary β)
    (hb : 0<b) (hC : 0<C) (h₃ : ThetaAlmostEqualPrimeTriples.Ordinary θ 3 b)
    (h₅ : FivePrimeUpper θ C) (hη : 0<η) :
    ∃ T V : ℕ, ∀ᶠ n : ℕ in atTop, Odd n →
      |first (window n θ) n (fun p => (S p:ℝ)/p-log p/2)-
        first (window n θ) n (residualModel T V)| ≤
          η*(triples (window n θ) (window n θ) (window n θ) n).card := by
  obtain ⟨T,V,_,h⟩ := joint he ht hk hβ hθ htop ord hb hC h₃ h₅ hη (show 0<(1:ℝ) by norm_num)
  exact ⟨T,V,h⟩

#print axioms centered_joint
#print axioms joint
#print axioms original
end
end Arxiv.«2501.03234».ThetaPrimeSummandPrediction
