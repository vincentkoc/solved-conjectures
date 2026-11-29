import ThetaHardySparseEnvelope
import ThetaHardyDegreeSpacing
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! At a critical product index, the binomial multiplier has an exponential transition. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyResonantWeights
open ThetaHardyBinomialWeights ThetaHardyEndpointWeights ThetaHardySparseEnvelope ThetaHardyLatticeEnvelope

def mass (k : ℕ) (d : ℝ) (N : ℕ) := (k:ℝ)*multiplier d N

lemma relative {m n : ℕ} (hm : 0< m) (hn : 0<n) (k : ℕ) (d : ℝ) :
    mass k d n=mass k d m*((m:ℝ)/n)^d := by
  rw [mass,mass,multiplier_form hm,multiplier_form hn,div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    rpow_neg (Nat.cast_nonneg m),rpow_neg (Nat.cast_nonneg n)]
  field_simp [(rpow_pos_of_pos (Nat.cast_pos.mpr hm) d).ne',(rpow_pos_of_pos (Nat.cast_pos.mpr hn) d).ne']

lemma above {d : ℕ → ℝ} (hd : ∀ k,0<d k) (D : Tendsto d atTop atTop)
    {m n : ℕ} (hm : 0< m) (h : m<n) {v : ℝ} (L : Tendsto (fun k => mass k (d k) m) atTop (𝓝 v)) :
    Tendsto (fun k => weight k (d k) n) atTop (𝓝 0) := by
  have hn := hm.trans h
  have pos : 0<(m:ℝ)/n := div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
  have lt : (m:ℝ)/n<1 := (div_lt_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast h)
  have Z := L.mul ((tendsto_rpow_atTop_of_base_lt_one ((m:ℝ)/n) (by linarith) lt).comp D)
  rw [mul_zero] at Z
  have M : Tendsto (fun k => mass k (d k) n) atTop (𝓝 0) :=
    Z.congr (fun k => (relative hm hn k (d k)).symm)
  apply squeeze_zero (fun k => (bounded (hd k).le hn k).1) _ M
  intro k
  have B := elementary k (rpow_nonneg (by positivity : (0:ℝ)≤1/n) (d k)) (ThetaHardyEndpointBlocks.bound (hd k).le hn)
  exact B.2.2

lemma saturates {d : ℕ → ℝ} (hd : ∀ k,0<d k) {n : ℕ} (hn : 0<n)
    (M : Tendsto (fun k => mass k (d k) n) atTop atTop) :
    Tendsto (fun k => weight k (d k) n) atTop (𝓝 1) := by
  have z : Tendsto (fun k => (loss (d k) n)^k) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun k => pow_nonneg (loss_bounds (hd k).le hn).1 _)) _
      (M.const_div_atTop (1:ℝ))
    filter_upwards [eventually_gt_atTop 0] with k hk
    have b := loss_bounds (hd k).le hn
    have v := ThetaHardyDegreeSpacing.geom b.1 b.2 hk
    rw [loss,sub_sub_cancel] at v
    have pos : 0< mass k (d k) n := by unfold mass multiplier;positivity
    rw [le_div_iff₀ pos]
    exact (le_of_eq (mul_comm ..)).trans (v.trans b.2)
  simpa only [sub_zero,weight] using z.const_sub 1


lemma below {d : ℕ → ℝ} (hd : ∀ k,0<d k) (D : Tendsto d atTop atTop)
    {m n : ℕ} (hn : 0<n) (h : n< m) {v : ℝ} (hp : 0<v) (L : Tendsto (fun k => mass k (d k) m) atTop (𝓝 v)) :
    Tendsto (fun k => weight k (d k) n) atTop (𝓝 1) := by
  have hm := hn.trans h
  have gt : 1<(m:ℝ)/n := (one_lt_div (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast h)
  have T := L.pos_mul_atTop hp ((tendsto_rpow_atTop_of_base_gt_one _ gt).comp D)
  have M : Tendsto (fun k => mass k (d k) n) atTop atTop :=
    T.congr (fun k => (relative hm hn k (d k)).symm)
  exact saturates hd hn M

theorem boundary {d : ℕ → ℝ} {m : ℕ} {v : ℝ} (L : Tendsto (fun k => mass k (d k) m) atTop (𝓝 v)) :
    Tendsto (fun k => weight k (d k) m) atTop (𝓝 (1-exp (-v))) := by
  have A : Tendsto (fun k : ℕ => (k:ℝ)*(-(multiplier (d k) m))) atTop (𝓝 (-v)) := by
    simpa only [mass,mul_neg] using L.neg
  simpa only [weight,loss,sub_eq_add_neg] using (tendsto_one_add_pow_exp_of_tendsto A).const_sub 1

#print axioms above
#print axioms below
#print axioms boundary
end Arxiv.«2501.03234».ThetaHardyResonantWeights
