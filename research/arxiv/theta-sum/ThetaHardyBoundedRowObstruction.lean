import ThetaHardyBoundedRowGeometry
import ThetaHardyCountableObstruction
import ThetaHardyRelativeMovingCutoff

/-! Any choice of boundedly many original rows with a correction from a countable compact set has vanishing small-ball success. -/
noncomputable section
open Finset Filter Topology Real Metric
namespace Arxiv.«2501.03234».ThetaHardyBoundedRowObstruction
open ThetaHardyBoundedRowValues (sums)
open ThetaHardyExtremeCutoff (cost)
open ThetaHardySignedTailApproximation (signedRows)
open ThetaSignedRowRemainder (evenRows)
open ThetaCharacterPrimeMeans (residual)
open ThetaPrimeDensity (primeSet)
open ThetaNaturalPrimeMeans (ProgressionMangoldt)
open ThetaHardyPrimeDensityFilter (ordinary zeroDensity)

def feasible (B : ℕ) (K : Set ℝ) (t : ℝ) (p : ℕ) : Prop :=
  ∃ A : Finset ℕ,A⊆evenRows p ∧ A.card≤B ∧ ∃ c∈K,|residual p-(c+signedRows p A/(p:ℝ))|≤t

def values (B : ℕ) (K : Set ℝ) : Set ℝ := (fun z : ℝ×ℝ => z.1+z.2) '' (K ×ˢ sums B)

lemma cost_limit (B : ℕ) : Tendsto (fun p : ℕ => (B:ℝ)*cost p/(p:ℝ)) atTop (𝓝 0) := by
  have G : Tendsto Nat.sqrt atTop atTop := tendsto_atTop.mpr (fun m =>
    (eventually_ge_atTop (m*m)).mono (fun p z => Nat.le_sqrt.mpr z))
  have L := tendsto_const_nhds (x:=(6:ℝ)*B) |>.div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp G)
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ L
  filter_upwards [G.eventually_ge_atTop 1,eventually_gt_atTop 0] with p sq pp
  have qp : (0:ℝ)<p.sqrt := Nat.cast_pos.mpr (by omega)
  have pos : (0:ℝ)<p := Nat.cast_pos.mpr pp
  simp only [Function.comp_apply]
  rw [div_le_div_iff₀ pos qp]
  have ub : (p.sqrt:ℝ)*p.sqrt≤p := by exact_mod_cast Nat.sqrt_le p
  have lb : (1:ℝ)≤p.sqrt := by exact_mod_cast sq
  have mid : (cost p:ℝ)*p.sqrt≤6*p := by
    unfold cost
    push_cast
    nlinarith only [ub,mul_nonneg qp.le (sub_nonneg.mpr lb)]
  nlinarith only [mul_le_mul_of_nonneg_left mid (Nat.cast_nonneg (α:=ℝ) B)]

lemma near {p B : ℕ} [Fact p.Prime] (odd : p%2=1) {K : Set ℝ} {t δ : ℝ}
    (hit : feasible B K t p) (margin : t+(B:ℝ)*cost p/p≤δ) :
    residual p∈cthickening δ (values B K) := by
  obtain ⟨A,sub,b,c,ck,err⟩ := hit
  obtain ⟨a,ak,geo⟩ := ThetaHardyBoundedRowGeometry.subtotal odd A sub
  have v : c+a∈values B K := ⟨(c,a),⟨ck,ThetaHardyBoundedRowValues.nested b ak⟩,rfl⟩
  apply mem_cthickening_of_dist_le _ _ _ _ v
  have pp := Nat.cast_pos (α:=ℝ) |>.mpr (Fact.out : p.Prime).pos
  rw [Real.dist_eq]
  have geom : |signedRows p A/p-a|≤(B:ℝ)*cost p/p := by
    rw [show signedRows p A/p-a=(signedRows p A-p*a)/p by field_simp,abs_div,abs_of_pos pp]
    exact div_le_div_of_nonneg_right (geo.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast b) (Nat.cast_nonneg _))) pp.le
  have tri := abs_sub_le (residual p) (c+signedRows p A/p) (c+a)
  rw [add_sub_add_left_eq_sub] at tri
  linarith only [margin,err,geom,tri]

def proportion (P : ℕ → Prop) (X : ℕ) := ((primeSet P X).card:ℝ)/(X.primeCounting:ℝ)

theorem small_ball (hAP : ProgressionMangoldt) (B : ℕ) {K : Set ℝ} (compact : IsCompact K) (count : K.Countable)
    {ε : ℝ} (he : 0<ε) : ∃ δ : ℝ,0<δ ∧ ∀ᶠ X : ℕ in atTop,proportion (feasible B K δ) X<ε := by
  have cl : IsCompact (values B K) := (compact.prod (ThetaHardyBoundedRowValues.compact B)).image
    (continuous_fst.add continuous_snd)
  have ct : (values B K).Countable := (count.prod (ThetaHardyBoundedRowValues.countable B)).image _
  obtain ⟨d,dp,window⟩ := ThetaHardyCountableObstruction.neighborhoods hAP cl.isClosed ct (half_pos he)
  let G (p : ℕ) := p.Prime ∧ p%2=1 ∧ (B:ℝ)*cost p/p≤d/2
  have good : ∀ᶠ p in ordinary,G p := by
    filter_upwards [ThetaHardyPrimeDensityFilter.odd,ThetaHardyPrimeDensityFilter.top.eventually
      ((cost_limit B).eventually_le_const (half_pos dp))] with p hp h
    exact ⟨hp.1,hp.2,h⟩
  have rare : zeroDensity (fun p => ¬G p) := good
  refine ⟨d/2,half_pos dp,?_⟩
  filter_upwards [window,rare.eventually_lt_const (half_pos he)] with X w q
  have inc := ThetaHardyRelativeMovingCutoff.cover (P:=feasible B K (d/2))
    (Q:=fun p => residual p∈cthickening d (values B K)) (R:=fun p => ¬G p) (fun p pr hit => by
      by_cases g : G p
      · let : Fact p.Prime := ⟨pr⟩
        exact Or.inl (near g.2.1 hit (by linarith only [g.2.2]))
      · exact Or.inr g) X
  change proportion (fun p => residual p∈cthickening d (values B K)) X<ε/2 at w
  change proportion (fun p => ¬G p) X<ε/2 at q
  exact inc.trans_lt ((add_lt_add w q).trans_eq (add_halves ε))

theorem shrinking (hAP : ProgressionMangoldt) (B : ℕ) {K : Set ℝ} (compact : IsCompact K) (count : K.Countable)
    {t : ℕ → ℝ} (tol : Tendsto t ordinary (𝓝 0)) : zeroDensity (fun p => feasible B K (t p) p) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨d,dp,w⟩ := small_ball hAP B compact count (half_pos he)
  have rare : zeroDensity (fun p => ¬t p≤d) := tol.eventually_le_const dp
  filter_upwards [w,rare.eventually_lt_const (half_pos he)] with X win z
  have inc := ThetaHardyRelativeMovingCutoff.cover (P:=fun p => feasible B K (t p) p) (Q:=feasible B K d)
    (R:=fun p => ¬t p≤d) (fun p _ hit => by
      by_cases b : t p≤d
      · obtain ⟨A,a,n,c,k,h⟩ := hit
        exact Or.inl ⟨A,a,n,c,k,h.trans b⟩
      · exact Or.inr b) X
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact inc.trans_lt ((add_lt_add win z).trans_eq (add_halves ε))

theorem necessary (hAP : ProgressionMangoldt) (A : ℕ → Finset ℕ) (c : ℕ → ℝ) (rows : ∀ p,p.Prime → A p⊆evenRows p)
    (correction : ∀ B : ℕ,∃ K : Set ℝ,IsCompact K ∧ K.Countable ∧ ∀ p,p.Prime → (A p).card≤B → c p∈K)
    (accurate : Tendsto (fun p => residual p-(c p+signedRows p (A p)/(p:ℝ))) ordinary (𝓝 0)) :
    Tendsto (fun p => (A p).card) ordinary atTop := by
  apply Filter.tendsto_atTop.mpr
  intro B
  let t (p : ℕ) := |residual p-(c p+signedRows p (A p)/(p:ℝ))|
  have tol : Tendsto t ordinary (𝓝 0) := by simpa only [abs_zero] using accurate.abs
  obtain ⟨K,compact,count,allowed⟩ := correction B
  have rare := shrinking hAP B compact count tol
  change zeroDensity (fun p => ¬B≤(A p).card)
  exact ThetaHardyPrimeDensityFilter.mono rare (fun p pr bad =>
    ⟨A p,rows p pr,by omega,c p,allowed p pr (by omega),le_rfl⟩)

theorem count_centering (hAP : ProgressionMangoldt) (A : ℕ → Finset ℕ) (g : ℕ → ℝ)
    (rows : ∀ p,p.Prime → A p⊆evenRows p)
    (accurate : Tendsto (fun p => residual p-(g (A p).card+signedRows p (A p)/(p:ℝ))) ordinary (𝓝 0)) :
    Tendsto (fun p => (A p).card) ordinary atTop := by
  apply necessary hAP A (fun p => g (A p).card) rows _ accurate
  intro B
  let K := g '' (Set.Iic B)
  have fin : K.Finite := (Set.finite_Iic B).image g
  exact ⟨K,fin.isCompact,fin.countable,fun p _ b => ⟨(A p).card,b,rfl⟩⟩

end Arxiv.«2501.03234».ThetaHardyBoundedRowObstruction
#print axioms Arxiv.«2501.03234».ThetaHardyBoundedRowObstruction.near
#print axioms Arxiv.«2501.03234».ThetaHardyBoundedRowObstruction.small_ball
#print axioms Arxiv.«2501.03234».ThetaHardyBoundedRowObstruction.shrinking

#print axioms Arxiv.«2501.03234».ThetaHardyBoundedRowObstruction.necessary

#print axioms Arxiv.«2501.03234».ThetaHardyBoundedRowObstruction.count_centering
