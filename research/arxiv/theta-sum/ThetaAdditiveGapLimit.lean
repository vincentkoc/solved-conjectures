import ThetaAdditiveGapTable
import ThetaGapBiasThree

/-! Summation over the first residue class identifies the actual gap mean
with the additive autocorrelation of the centered progression table. -/
namespace Arxiv.«2501.03234».ThetaAdditiveGapLimit
open Finset Filter Real MeasureTheory ThetaAdditiveGapTable ThetaAdditiveGapKernel ThetaPairEmpirical
open ThetaClassPairLaws ThetaClassPairMoments ThetaShortClassMeans ThetaLocalPrimeCounts ThetaShortPrimeInterval
open ThetaGapBiasThree ThetaPairBiasThree ThetaShortConditionalLaw ThetaConditionalHaar
open ThetaPrimeLaw ThetaProfiniteUnits ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans ThetaAlmostPeriodicWindows
open scoped Topology
noncomputable section

variable {q : ℕ} [NeZero q]
def cell (a b : ZMod q) (X H : ℕ) := selected q a.val q b.val X H
def gap (d : ZMod q) (X H : ℕ) := (pairs X H).filter (fun z => (z.2 : ZMod q)-z.1=d)

theorem mem_cell (a b : ZMod q) (X H : ℕ) (z : Σ _ : ℕ,ℕ) :
    z∈cell a b X H ↔ z∈pairs X H ∧ (z.1:ZMod q)=a ∧ (z.2:ZMod q)=b := by
  have e (p : ℕ) (a : ZMod q) : p%q=a.val ↔ (p:ZMod q)=a := by
    rw [←ZMod.val_natCast];exact (ZMod.val_injective q).eq_iff
  simp only [cell,selected,pairs,mem_sigma,window,ThetaLocalIntervalTests.cell,mem_filter,e];tauto

theorem decompose (d : ZMod q) (X H : ℕ) (f : ℝ×ℝ → ℝ) :
    total (gap d X H) f=∑ a : ZMod q,total (cell a (a+d) X H) f := by
  have hm (z : Σ _ : ℕ,ℕ) (_ : z∈gap d X H) : (z.1 : ZMod q)∈(univ : Finset (ZMod q)) := mem_univ _
  rw [total,←sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro a _
  unfold total
  congr 1
  ext z
  simp only [gap,mem_filter,mem_cell]
  constructor
  · rintro ⟨⟨hz,hd⟩,ha⟩;refine ⟨hz,ha,?_⟩;rw [←ha,←hd];abel
  · rintro ⟨hz,ha,hb⟩;refine ⟨⟨hz,?_⟩,ha⟩;rw [ha,hb];abel

theorem empty {a b : ZMod q} {X H : ℕ} (hx : q≤X)
    (h : ¬(a.val.Coprime q ∧ b.val.Coprime q)) : cell a b X H=∅ := by
  apply eq_empty_iff_forall_notMem.mpr;intro z hz
  obtain ⟨hp,ha,hb⟩ := (mem_cell ..).mp hz
  obtain ⟨h₁,h₂⟩ := mem_sigma.mp hp
  simp only [sample,mem_primes,mem_Ioc,and_true] at h₁ h₂
  apply h
  exact ⟨ha ▸ unit_of_large h₁.2 (by have := h₁.1.1;omega),hb ▸ unit_of_large h₂.2 (by have := h₁.1.1;have := h₂.1.1;omega)⟩

theorem products {θ : ℝ} (hθ : 0<θ) (ht : θ≤1) (h : Equidistributed θ) (hAP : ProgressionMangoldt)
    {F : G →₁[haar] ℝ} (hF : Represents residual F) {H : ℕ → ℕ} (hH : ∀ᶠ X : ℕ in atTop,Admits θ X (H X))
    (a b : ZMod q) : Tendsto (fun X => scale X (H X)*total (cell a b X (H X)) test) atTop
      (𝓝 (table hAP F a*table hAP F b)) := by
  classical
  by_cases ha : a.val.Coprime q
  · by_cases hb : b.val.Coprime q
    · have hw := tests hθ ht h hAP (NeZero.pos q) a.val_lt ha (NeZero.pos q) b.val_lt hb hF hH
        (show Continuous test by unfold test ThetaPairBiasThree.center;fun_prop) 2 ThetaPairBiasThree.growth
      have hc := pair_count hθ ht h hAP (NeZero.pos q) a.val_lt ha (NeZero.pos q) b.val_lt hb hF hH
      have L := hc.mul hw
      rw [ProbabilityMeasure.toMeasure_prod,show test=fun z : ℝ×ℝ => ThetaPairBiasThree.center z.1*ThetaPairBiasThree.center z.2 from rfl,
        integral_prod_mul ThetaPairBiasThree.center ThetaPairBiasThree.center] at L
      rw [show weight q q*((∫ x,ThetaPairBiasThree.center x ∂(law F (positive hAP (NeZero.pos q) a.val_lt ha)))*
          (∫ x,ThetaPairBiasThree.center x ∂(law F (positive hAP (NeZero.pos q) b.val_lt hb))))=table hAP F a*table hAP F b by
          simp only [table,dif_pos ha,dif_pos hb,weight];ring] at L
      have hφ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
      apply L.congr'
      filter_upwards [hc.eventually_const_lt (show 0<weight q q by unfold weight;positivity)] with X hx
      let z := cell a b X (H X)
      have hn : z.Nonempty := by by_contra he;change 0<_*(z.card:ℝ) at hx;rw [not_nonempty_iff_eq_empty.mp he] at hx;simp at hx
      have hz : (z.card:ℝ)≠0 := by exact_mod_cast hn.card_pos.ne'
      change (scale X (H X)*z.card)*(∫ v,test v ∂(empirical z))=scale X (H X)*total z test
      rw [ThetaPairEmpirical.integral_empirical (f:=test) hn (by unfold test ThetaPairBiasThree.center;fun_prop)]
      change (scale X (H X)*z.card)*(total z test/z.card)=scale X (H X)*total z test
      field_simp
    · simp only [table,dif_neg hb,mul_zero]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop q] with X hx
      simp [empty hx (show ¬(a.val.Coprime q ∧ b.val.Coprime q) by tauto),total]
  · simp only [table,dif_neg ha,zero_mul]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop q] with X hx
    simp [empty hx (show ¬(a.val.Coprime q ∧ b.val.Coprime q) by tauto),total]

theorem original {θ : ℝ} (hθ : 0<θ) (ht : θ≤1) (h : Equidistributed θ) (hAP : ProgressionMangoldt)
    {F : G →₁[haar] ℝ} (hF : Represents residual F) {H : ℕ → ℕ} (hH : ∀ᶠ X : ℕ in atTop,Admits θ X (H X))
    (d : ZMod q) : Tendsto (fun X => scale X (H X)*total (gap d X (H X)) test) atTop
      (𝓝 (kernel (table hAP F) d)) := by
  apply (tendsto_finsetSum univ (fun a _ => products hθ ht h hAP hF hH a (a+d))).congr
  intro X;rw [decompose,mul_sum]

#print axioms original
end
end Arxiv.«2501.03234».ThetaAdditiveGapLimit
