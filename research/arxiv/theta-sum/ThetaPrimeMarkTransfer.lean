import ThetaTernarySummandApproximation
import ThetaPrimeLaw

/-! Quantitative transfer for averages over the prime targets. -/
namespace Arxiv.«2501.03234».ThetaPrimeMarkTransfer
open Finset Filter Real ThetaNaturalPrimeMeans ThetaPrimeLaw
open scoped Topology
noncomputable section

theorem compare (f g : ℕ → ℝ) (X : ℕ) :
    |primeMean f X-primeMean g X|≤primeMean (fun p => |f p-g p|) X := by
  simp only [primeMean,←sub_div,←sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) X.primeCounting)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg (α:=ℝ) X.primeCounting)

theorem global {f g w : ℕ → ℝ} {η : ℝ} (hη : 0<η) (hw : ∀ p,|w p|≤1)
    (he : ∀ᶠ X : ℕ in atTop,(∑ p∈Nat.primesLE X,(f p-g p)^2)≤η^2*X.primeCounting) :
    ∀ᶠ X : ℕ in atTop, |primeMean (fun p => w p*f p) X-primeMean (fun p => w p*g p) X|≤η := by
  filter_upwards [he,Nat.tendsto_primeCounting.eventually_gt_atTop (0:ℕ)] with X he hx
  have hp : 0<(X.primeCounting:ℝ) := by exact_mod_cast hx
  apply (compare _ _ _).trans
  rw [primeMean,div_le_iff₀ hp]
  have h₁ (p : ℕ) : |w p*f p-w p*g p|≤|f p-g p| := by
    rw [←mul_sub,abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw p) (abs_nonneg (f p-g p))
  apply (sum_le_sum (fun p _ => h₁ p)).trans
  have h₂ (p : ℕ) : 2*η*|f p-g p|≤(f p-g p)^2+η^2 := by
    have h := sq_nonneg (|f p-g p|-η)
    nlinarith only [h,sq_abs (f p-g p)]
  have h₃ := sum_le_sum (s:=Nat.primesLE X) (fun p _ => h₂ p)
  simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.primesLE_card_eq_primeCounting] at h₃
  apply (mul_le_mul_iff_right₀ (show 0<2*η by positivity)).mp
  linarith only [h₃,he]

theorem eventual {f g : ℕ → ℝ} {η : ℝ} (hη : 0<η)
    (he : ∀ᶠ p : ℕ in atTop,p.Prime → |f p-g p|≤η) :
    ∀ᶠ X : ℕ in atTop, |primeMean f X-primeMean g X|≤2*η := by
  let h (p : ℕ) := max 0 (|f p-g p|-η)
  have hh : Tendsto (primeMean h) atTop (𝓝 0) := by
    apply prime_mean_of_convergence
    intro ε hε
    filter_upwards [he] with p hp hpr
    have hz : h p=0 := max_eq_left (sub_nonpos.mpr (hp hpr))
    simpa only [hz,sub_self,abs_zero] using hε
  filter_upwards [hh.eventually_lt_const hη,Nat.tendsto_primeCounting.eventually_gt_atTop (0:ℕ)] with X hx hX
  have ha := mean_mono (f:=fun p => |f p-g p|) (g:=fun p => h p+η)
    (fun p => by dsimp [h];linarith only [le_max_right 0 (|f p-g p|-η)]) X
  rw [mean_add h (fun _ => η)] at ha
  have hconst : primeMean (fun _ => η) X=η := by
    simp [primeMean,Nat.primesLE_card_eq_primeCounting,show X.primeCounting≠0 by omega]
  rw [hconst] at ha
  exact (compare f g X).trans (by linarith only [ha,hx])

#print axioms global
#print axioms eventual
end
end Arxiv.«2501.03234».ThetaPrimeMarkTransfer
