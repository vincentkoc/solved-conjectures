import ThetaSameClassEnergy

/-! Both endpoints of pairs in a common mod-q class have the unrestricted
one-prime marginal for every continuous test of polynomial growth. -/
namespace Arxiv.«2501.03234».ThetaSameClassMarginals
open Filter Finset Real MeasureTheory ThetaAdditiveGapTable ThetaAdditiveGapLimit ThetaGapBiasThree
open ThetaClassPairLaws ThetaClassPairMoments ThetaShortConditionalLaw ThetaConditionalHaar
open ThetaPrimeLaw ThetaProfiniteUnits ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans ThetaIdentityFiber
open ThetaAlmostPeriodicWindows ThetaPairEmpirical ThetaGapFourierCoefficients
open scoped Topology
noncomputable section
variable {q : ℕ} [NeZero q]

def row (hAP : ProgressionMangoldt) (F : G →₁[haar] ℝ) (f : ℝ → ℝ) (a : ZMod q) :=
  if hu : a.val.Coprime q then 1/(q.totient:ℝ)*(∫ x,f x ∂(law F (positive hAP (NeZero.pos q) a.val_lt hu))) else 0

theorem sum_rows (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {f : ℝ → ℝ} (hf : Continuous f) {K : ℝ} (k : ℕ) (hg : ∀ x,|f x|≤K*(1+|x|^k)) :
    Tendsto (primeMean (fun p => f (residual p))) atTop (𝓝 (∑ a : ZMod q,row hAP F f a)) := by
  let m (a : ZMod q) (p : ℕ) := if (p:ZMod q)=a then f (residual p) else 0
  have each (a : ZMod q) : Tendsto (primeMean (m a)) atTop (𝓝 (row hAP F f a)) := by
    unfold row
    split_ifs with hu
    · have hw := ThetaShortClassMeans.factor (NeZero.pos q) a.val_lt hu hAP
        (ThetaClassResidualLaws.ordinary_tests hAP (NeZero.pos q) a.val_lt hu hF hf k hg)
      have he (p : ℕ) : p%q=a.val ↔ (p:ZMod q)=a := by rw [←ZMod.val_natCast];exact (ZMod.val_injective q).eq_iff
      simpa only [selectClass,he,ite_mul,one_mul,zero_mul,m,ThetaCharacterPrimeMeans.residual] using hw
    · apply primeMean_of_close (g:=fun _ => 0)
      · intro ε he
        filter_upwards [eventually_gt_atTop q] with p hp hprime
        have hn : (p:ZMod q)≠a := fun hh => hu (hh ▸ unit_of_large hprime hp)
        simpa only [m,if_neg hn,sub_self,abs_zero] using he
      · apply tendsto_const_nhds.congr;intro X;simp [primeMean]
  apply (tendsto_finsetSum univ (fun a _ => each a)).congr
  intro X
  simp only [primeMean,←sum_div]
  rw [sum_comm];simp [m]

def side (s : Bool) (z : ℝ×ℝ) := if s then z.1 else z.2

theorem cell_marginal {θ : ℝ} (hθ : 0<θ) (ht : θ≤1) (h : Equidistributed θ) (hAP : ProgressionMangoldt)
    {F : G →₁[haar] ℝ} (hF : Represents residual F) {H : ℕ → ℕ} (hH : ∀ᶠ X : ℕ in atTop,Admits θ X (H X))
    {f : ℝ → ℝ} (hf : Continuous f) {K : ℝ} (hK : 0≤K) (k : ℕ) (hg : ∀ x,|f x|≤K*(1+|x|^k))
    (s : Bool) (a : ZMod q) :
    Tendsto (fun X => scale X (H X)*total (cell a a X (H X)) (f ∘ side s)) atTop
      (𝓝 (1/(q.totient:ℝ)*row hAP F f a)) := by
  classical
  by_cases ha : a.val.Coprime q
  · let μ := law F (positive hAP (NeZero.pos q) a.val_lt ha)
    have hs : Continuous (f ∘ side s) := by cases s <;> simp [side,Function.comp_def] <;> fun_prop
    have hbound (z : ℝ×ℝ) : |(f ∘ side s) z|≤K*(1+|z.1|^k+|z.2|^k) := by
      apply (hg _).trans;apply mul_le_mul_of_nonneg_left _ hK
      cases s <;> simp [side]
    have hprod : (∫ z,(f ∘ side s) z ∂(μ.prod μ))=∫ x,f x ∂μ := by
      rw [ProbabilityMeasure.toMeasure_prod]
      cases s
      · simpa [side,Function.comp_def] using integral_prod_mul (μ:=(μ:Measure ℝ)) (ν:=(μ:Measure ℝ)) (fun _ : ℝ => (1:ℝ)) f
      · simpa [side,Function.comp_def] using integral_prod_mul (μ:=(μ:Measure ℝ)) (ν:=(μ:Measure ℝ)) f (fun _ : ℝ => (1:ℝ))
    have hw := tests hθ ht h hAP (NeZero.pos q) a.val_lt ha (NeZero.pos q) a.val_lt ha hF hH hs k hbound
    have hc := pair_count hθ ht h hAP (NeZero.pos q) a.val_lt ha (NeZero.pos q) a.val_lt ha hF hH
    have L := hc.mul hw
    change Tendsto _ _ (𝓝 (weight q q*(∫ z,(f ∘ side s) z ∂(μ.prod μ)))) at L
    rw [hprod] at L
    have he : weight q q*(∫ x,f x ∂μ)=1/(q.totient:ℝ)*row hAP F f a := by simp [row,ha,weight,μ,mul_assoc]
    rw [he] at L
    have hφ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    apply L.congr'
    filter_upwards [hc.eventually_const_lt (show 0<weight q q by unfold weight;positivity)] with X hx
    let z := cell a a X (H X)
    have hn : z.Nonempty := by by_contra hh;change 0<_*(z.card:ℝ) at hx;rw [not_nonempty_iff_eq_empty.mp hh] at hx;simp at hx
    have hz : (z.card:ℝ)≠0 := by exact_mod_cast hn.card_pos.ne'
    change (scale X (H X)*z.card)*(∫ v,(f ∘ side s) v ∂(empirical z))=scale X (H X)*total z (f ∘ side s)
    rw [integral_empirical (f:=f ∘ side s) hn hs.measurable]
    change (scale X (H X)*z.card)*(total z (f ∘ side s)/z.card)=_
    field_simp
  · simp only [row,dif_neg ha,mul_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop q] with X hx
    simp [ThetaAdditiveGapLimit.empty hx (show ¬(a.val.Coprime q ∧ a.val.Coprime q) by tauto),total]

theorem marginal {θ : ℝ} (hθ : 0<θ) (ht : θ≤1) (h : Equidistributed θ) (hAP : ProgressionMangoldt)
    {F : G →₁[haar] ℝ} (hF : Represents residual F) {H : ℕ → ℕ} (hH : ∀ᶠ X : ℕ in atTop,Admits θ X (H X))
    {f : ℝ → ℝ} (hf : Continuous f) {K : ℝ} (hK : 0≤K) (k : ℕ) (hg : ∀ x,|f x|≤K*(1+|x|^k))
    {L : ℝ} (hL : Tendsto (primeMean (fun p => f (residual p))) atTop (𝓝 L)) (s : Bool) :
    Tendsto (fun X => total (gap (0:ZMod q) X (H X)) (f ∘ side s)/(gap (0:ZMod q) X (H X)).card) atTop (𝓝 L) := by
  have he := tendsto_nhds_unique (sum_rows (q:=q) hAP hF hf k hg) hL
  have T := tendsto_finsetSum univ (fun a _ => cell_marginal hθ ht h hAP hF hH hf hK k hg s (a:ZMod q))
  simp only [←mul_sum,he] at T
  have hraw : Tendsto (fun X => scale X (H X)*total (gap (0:ZMod q) X (H X)) (f ∘ side s)) atTop
      (𝓝 (1/(q.totient:ℝ)*L)) := by simpa only [ThetaAdditiveGapLimit.decompose,add_zero] using T
  have hc := ThetaAdditiveGapCounts.mass hθ ht h hAP hF hH (0:ZMod q)
  rw [ThetaSameClassEnergy.density_zero] at hc
  have hφ : 0<1/(q.totient:ℝ) := by have := Nat.totient_pos.mpr (NeZero.pos q);positivity
  have D := hraw.div hc hφ.ne'
  rw [mul_div_cancel_left₀ _ hφ.ne'] at D
  apply D.congr'
  filter_upwards [hc.eventually_const_lt hφ] with X hx
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hx.ne')

#print axioms marginal
end
end Arxiv.«2501.03234».ThetaSameClassMarginals
