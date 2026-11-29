import ThetaHardyCoordinateCovariance
import Mathlib.Analysis.Normed.Group.Tannery

/-! The scaled prime-coordinate covariance tends uniformly in the profinite unit
to a positive Dirichlet series, for every positive excess exponent. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyUniformCorrelation
open ThetaHardyPowerFunction ThetaProfiniteUnits ThetaSignedExtremeSpectrum ThetaHardyPrimeOrbitMean
open ThetaHardyFlipTerms ThetaHardyCoordinateCovariance ThetaHardyPowerTail

abbrev Sample := {p : ℕ // p.Prime} × G
def large : Filter Sample := comap (fun y : Sample => y.1.val) atTop
def limiting (d : ℝ) (z : ℕ×ℕ) := if primitive z then weight z^(1+d)*(1/(z.1:ℝ)/z.2) else 0
def constant (d : ℝ) := ∑' z,limiting d z

lemma eventual {P : Sample → Prop} :
    (∀ᶠ y in large,P y) ↔ ∃ N : ℕ,∀ p≥N,∀ hp : p.Prime,∀ x : G,P (⟨p,hp⟩,x) := by
  change {y : Sample | P y}∈comap (fun y : Sample => y.1.val) atTop ↔ _
  rw [Filter.mem_comap']
  change (∀ᶠ p : ℕ in atTop,∀ ⦃y : Sample⦄,y.1.val=p → P y) ↔ _
  rw [eventually_atTop]
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N,fun p hN hp x => h p hN (y:=(⟨p,hp⟩,x)) rfl⟩
  · rintro ⟨N,h⟩
    refine ⟨N,fun p hN y hy => ?_⟩
    exact h y.1.val (hy.symm ▸ hN) y.1.property y.2

lemma limit_corr {u c : ℕ} (h : primitive (u,c)) :
    Tendsto (fun y : Sample => corr y.1.property u c y.2) large (𝓝 (1/(u:ℝ)/c)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  apply eventual.mpr
  obtain ⟨K,hK⟩ := exists_nat_gt (((u:ℝ)*(2*c+1)+2)/ε+1)
  refine ⟨max (K+3) (c+1),?_⟩
  intro p hN hp x
  have hp' : p≠2 := by omega
  have cpos : 0<c := by have ho := h.2.1;change c%2=1 at ho;omega
  have pc : p.Coprime c := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt cpos (by omega))
  have C := correlation hp (hp.mod_two_eq_one_iff_ne_two.mpr hp') h.1 h.2.1 h.2.2 pc x
  change dist (corr hp u c x) (1/(u:ℝ)/c)<ε
  rw [Real.dist_eq]
  apply C.trans_lt
  rw [div_lt_iff₀ (den hp)]
  have hk : (K:ℝ)≤p := by exact_mod_cast (show K≤p by omega)
  have d : ((u:ℝ)*(2*c+1)+2)/ε < (p:ℝ)-1 := by linarith only [hk,hK]
  linarith only [(div_lt_iff₀ he).mp d]

lemma stable {z : ℕ×ℕ} (h : primitive z) {p : ℕ} (hp : p.Prime) (hi : 2 < p) (hup : z.1<p) :
    primitive (stretch p z) := by
  have up : 0<z.1 := by have ho := h.1;omega
  have pc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt up hup)
  refine ⟨h.1,?_,pc.symm.mul_right h.2.2⟩
  change (p*z.2)%2=1
  rw [Nat.mul_mod,hp.mod_two_eq_one_iff_ne_two.mpr (by omega),h.2.1]

lemma single (d : ℝ) (z : ℕ×ℕ) :
    Tendsto (fun y : Sample => coefficient y.1.property d y.2 z) large (𝓝 (limiting d z)) := by
  by_cases h : primitive z
  · change Tendsto _ _ (𝓝 (if primitive z then _ else 0))
    rw [if_pos h]
    have C := (limit_corr (u:=z.1) (c:=z.2) h).const_mul (weight z^(1+d))
    apply C.congr'
    apply eventual.mpr
    exact ⟨z.1+3,fun p hN hp x => by
      change _=coefficient hp d x z
      simp [coefficient,stable h hp (by omega) (by omega)]⟩
  · have eq (y : Sample) : coefficient y.1.property d y.2 z=0 := by
      unfold coefficient
      rw [if_neg (fun hh => h (primitive_down hh))]
    simp only [eq,limiting,if_neg h]
    exact tendsto_const_nhds

lemma absolute {d : ℝ} (hd : 0<d) : Summable (limiting d) := by
  apply Summable.of_norm_bounded (summable_weights hd)
  intro z
  unfold limiting
  have W := rpow_nonneg (weight_nonneg z) (1+d)
  split_ifs with h
  · have hu : 1≤z.1 := by have ho:=h.1;omega
    have hc : 1≤z.2 := by have ho:=h.2.1;omega
    have a : (1:ℝ)≤z.1 := by exact_mod_cast hu
    have b : (1:ℝ)≤z.2 := by exact_mod_cast hc
    have T : (1:ℝ)/z.1/z.2 ≤ 1 := (div_le_one (by linarith)).mpr (((div_le_one (by linarith)).mpr a).trans b)
    rw [Real.norm_of_nonneg (mul_nonneg W (by positivity))]
    simpa using mul_le_mul_of_nonneg_left T W
  · simpa using W

lemma one_le {d : ℝ} (hd : 0<d) : 1 ≤ constant d := by
  have h (z : ℕ×ℕ) : 0 ≤ limiting d z := by
    unfold limiting
    split_ifs
    · exact mul_nonneg (rpow_nonneg (weight_nonneg _) _) (by positivity)
    · rfl
  have L := (absolute hd).sum_le_tsum {(1,1)} (fun z _ => h z)
  simpa [limiting,primitive,weight,constant] using L

theorem uniform {d : ℝ} (hd : 0<d) :
    Tendsto (fun y : Sample => covariance y.1.property d y.2/scale y.1.val d) large (𝓝 (constant d)) := by
  have H := tendsto_tsum_of_dominated_convergence (f:=fun (y : Sample) z => coefficient y.1.property d y.2 z)
    (summable_weights hd) (single d) (Eventually.of_forall fun y z => ThetaHardyCoordinateCovariance.major y.1.property d y.2 z)
  apply H.congr'
  apply eventual.mpr
  refine ⟨3,fun p hN hp x => ?_⟩
  change (∑' z,coefficient hp d x z)=covariance hp d x/scale p d
  rw [exact_series hp (hp.mod_two_eq_one_iff_ne_two.mpr (by omega)) hd,mul_div_cancel_left₀ _ (scale_pos hp d).ne']

theorem positive {d : ℝ} (hd : 0<d) :
    ∃ P : ℕ,∀ p≥P,∀ hp : p.Prime,∀ x : G, scale p d/2 < covariance hp d x := by
  have H := eventual.mp ((uniform hd).eventually_const_lt (show (1/2:ℝ)<constant d by linarith only [one_le hd]))
  obtain ⟨P,h⟩ := H
  refine ⟨P,fun p hN hp x => ?_⟩
  have L := (lt_div_iff₀ (scale_pos hp d)).mp (h p hN hp x)
  linarith only [L]

#print axioms uniform
#print axioms one_le
#print axioms positive
end Arxiv.«2501.03234».ThetaHardyUniformCorrelation
