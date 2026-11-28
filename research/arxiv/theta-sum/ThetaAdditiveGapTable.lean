import ThetaClassPairMoments
import ThetaPairBiasThree
import ThetaAdditiveGapKernel

/-! The centered one-prime mean carried by each additive residue class. -/
namespace Arxiv.«2501.03234».ThetaAdditiveGapTable
open Filter Finset Real MeasureTheory ThetaCharacterPrimeMeans ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaProfiniteUnits ThetaShortConditionalLaw ThetaConditionalHaar ThetaPairBiasThree ThetaIdentityFiber
open ThetaShortClassMeans ThetaDiagonalConstant
open scoped Topology
noncomputable section

variable {q : ℕ} [NeZero q]

def table (hAP : ProgressionMangoldt) (F : G →₁[haar] ℝ) (a : ZMod q) : ℝ :=
  if h : a.val.Coprime q then 1/(q.totient:ℝ)*(∫ x,center x ∂(law F (positive hAP (NeZero.pos q) a.val_lt h))) else 0

def mask (a : ZMod q) (p : ℕ) : ℝ := if (p:ZMod q)=a then center (residual p) else 0

theorem unit_of_large {p : ℕ} (hp : p.Prime) (hq : q<p) : (p:ZMod q).val.Coprime q := by
  have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd (NeZero.pos q) h).not_gt hq)
  rw [←ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val,ZMod.isUnit_iff_coprime]
  exact hc

theorem mask_mean (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F) (a : ZMod q) :
    Tendsto (primeMean (mask a)) atTop (𝓝 (table hAP F a)) := by
  unfold table
  split_ifs with hu
  · have hg (x : ℝ) : |center x|≤(1+|diagonalConstant|)^1*(1+|x|^1) := by
      simpa [center] using ThetaResidualMoments.centered_growth diagonalConstant 1 x
    have hw := ThetaShortClassMeans.factor (NeZero.pos q) a.val_lt hu hAP
      (ThetaClassResidualLaws.ordinary_tests hAP (NeZero.pos q) a.val_lt hu hF (show Continuous center by unfold center;fun_prop) 1 hg)
    apply hw.congr
    intro X
    congr 1
    funext p
    have he : p%q=a.val ↔ (p:ZMod q)=a := by rw [←ZMod.val_natCast];exact (ZMod.val_injective q).eq_iff
    simp only [mask,selectClass,he,ite_mul,one_mul,zero_mul];rfl
  · apply primeMean_of_close (g:=fun _ => 0)
    · intro ε he
      filter_upwards [eventually_gt_atTop q] with p hq hp
      have hne : (p:ZMod q)≠a := fun ha => hu (ha ▸ unit_of_large hp hq)
      simpa [mask,hne] using he
    · apply tendsto_const_nhds.congr;intro X;simp [primeMean]

theorem weighted (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F) (v : ZMod q → ℝ) :
    Tendsto (primeMean (fun p => v p*center (residual p))) atTop (𝓝 (∑ a : ZMod q,v a*table hAP F a)) := by
  have L := tendsto_finsetSum univ (fun a _ => (mask_mean hAP hF a).const_mul (v a))
  apply L.congr
  intro X
  simp only [primeMean,←mul_div_assoc,←sum_div,mul_sum]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro p _
  simp [mask,mul_ite]

theorem centered (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F) :
    ∑ a : ZMod q,table hAP F a=0 := by
  have h₁ := weighted hAP hF (fun _ : ZMod q => (1:ℝ))
  simp only [one_mul] at h₁
  have h₂ := (S_second_order_prime_mean hAP).sub (ThetaPairDyadic.ones.const_mul diagonalConstant)
  simp only [mul_one,sub_self] at h₂
  apply tendsto_nhds_unique h₁ (h₂.congr ?_)
  intro X
  simp only [center,ThetaCharacterPrimeMeans.residual,primeMean,←mul_div_assoc,mul_sum,mul_one,←sub_div,sum_sub_distrib]

#print axioms weighted
#print axioms centered
end
end Arxiv.«2501.03234».ThetaAdditiveGapTable
