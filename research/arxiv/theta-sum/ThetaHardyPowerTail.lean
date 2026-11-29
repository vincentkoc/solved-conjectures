import ThetaHardyMellinApproximation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Uniform fixed-cutoff approximation for every signed normalized moment above degree one. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyPowerTail
open ThetaSignedExtremeSpectrum ThetaHardyExtremeCutoff ThetaPrimitiveHardyInjection
open ThetaHardyMellinApproximation ThetaSignedHardyPower ThetaExtremeHardyLabels
open ThetaDiagonal (sign)
open ThetaRowVariationLower (root)

theorem summable_weights {d : ℝ} (hd : 0<d) :
    Summable (fun z : ℕ × ℕ => weight z^(1+d)) := by
  let f (n : ℕ) : ℝ := ((n : ℝ)^(1+d))⁻¹
  have h : Summable f := Real.summable_nat_rpow_inv.mpr (by linarith)
  have hnorm : Summable (fun n : ℕ => ‖f n‖) := h.norm
  apply (summable_mul_of_summable_norm (f:=f) (g:=f) hnorm hnorm).congr
  rintro ⟨u,b⟩
  change ((u : ℝ)^(1+d))⁻¹*((b : ℝ)^(1+d))⁻¹ = (1/(↑(u*b : ℕ) : ℝ))^(1+d)
  rw [one_div,inv_rpow (Nat.cast_nonneg _),Nat.cast_mul,mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  rw [mul_inv_rev,mul_comm]

lemma grow_labels {J H : ℕ} (hj : J ≤ H) : labels J ⊆ labels H := by
  rintro ⟨u,b⟩ hz
  obtain ⟨hu,hb,ho,hb',hc,hq⟩ := spec.mp hz
  exact spec.mpr ⟨⟨hu.1,hu.2.trans hj⟩,⟨hb.1,hb.2.trans hj⟩,ho,hb',hc,hq.trans hj⟩

lemma label_back {H J : ℕ} {u b : ℕ} (hz : (u,b) ∈ labels H) (h : u*b ≤ J) : (u,b) ∈ labels J := by
  obtain ⟨hu,hb,ho,hb',hc,_⟩ := spec.mp hz
  exact spec.mpr ⟨⟨hu.1,(Nat.le_mul_of_pos_right _ hb.1).trans h⟩,
    ⟨hb.1,(Nat.le_mul_of_pos_left _ hu.1).trans h⟩,ho,hb',hc,h⟩

theorem uniform_tail {d : ℝ} (hd : 0<d) {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℕ, ∀ J ≥ K, ∀ H ≥ J, ∑ z ∈ labels H \ labels J, weight z^(1+d)<ε := by
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp (summable_weights hd) ε hε
  refine ⟨s.sup (fun z => z.1*z.2),?_⟩
  intro J hJ H _
  apply lt_of_le_of_lt (le_abs_self _) (hs _ ?_)
  apply disjoint_left.mpr
  rintro ⟨u,b⟩ hz hmem
  exact (mem_sdiff.mp hz).2 (label_back (mem_sdiff.mp hz).1 ((le_sup (f:=fun z => z.1*z.2) hmem).trans hJ))

theorem difference {p J H : ℕ} [Fact p.Prime] (h : J≤H) (d : ℝ) :
    |model p H d-model p J d| ≤ ∑ z ∈ labels H \ labels J, weight z^(1+d) := by
  unfold model
  rw [← sum_sdiff_eq_sub (grow_labels h)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro z _
  rw [abs_mul,abs_of_nonneg (rpow_nonneg (weight_nonneg _) _)]
  unfold ThetaDiagonal.sign
  split_ifs <;> norm_num

theorem approximation {d : ℝ} (hd : 0<d) {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℕ, ∀ H ≥ K, ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, p%2=1 →
      |moment p d-@model p H ⟨hp⟩ d|<ε := by
  have hε' : 0<ε/2 := by linarith
  obtain ⟨K,hK⟩ := uniform_tail hd hε'
  refine ⟨K,?_⟩
  intro H hH
  have ht : Tendsto root atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/8)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [uniform hd hε',ht.eventually_ge_atTop H] with p hp₁ hroot hp ho
  let : Fact p.Prime := ⟨hp⟩
  have hmiddle := (difference (p:=p) hroot d).trans_lt (hK H hH _ hroot)
  linarith only [abs_sub_le (moment p d) (model p (root p) d) (model p H d),hp₁ hp ho,hmiddle]

#print axioms summable_weights
#print axioms uniform_tail
#print axioms approximation
end Arxiv.«2501.03234».ThetaHardyPowerTail
