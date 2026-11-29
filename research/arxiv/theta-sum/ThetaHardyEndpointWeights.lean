import ThetaHardyEndpointTriangles
import ThetaHardyPowerReflection

/-! The Mellin multipliers of the product layers recover the centered Hardy mark in L². -/
noncomputable section
open Finset Filter Topology MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaHardyEndpointWeights
open ThetaHardyEndpointRows ThetaHardyEndpointNumerators ThetaHardyEndpointTriangles ThetaHardyHyperbolicEndpoint
open ThetaProfiniteUnits ThetaSignedExtremeSpectrum ThetaHardyPowerPeriods ThetaHardyPowerFunction
open ThetaHardyPowerReflection ThetaHardyPowerTail

def multiplier (d : ℝ) (n : ℕ) := (1/(n:ℝ))^d
def smooth (d : ℝ) (N : ℕ) : H :=
  ∑ i ∈ range N,multiplier d (i+1) • (cutoff (i+1)-cutoff i)
def summand (d : ℝ) (z : ℕ×ℕ) (x : G) := ThetaHardyPowerFunction.term d z x-aTerm d z
def centered (d : ℝ) (x : G) := mark d x-center d
def markL2 {d : ℝ} (hd : 0 < d) : H :=
  (((continuous_mark hd).sub (continuous_const (y:=center d))).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).toLp _
lemma coe_mark {d : ℝ} (hd : 0 < d) : (fun x => markL2 hd x) =ᵐ[haar] centered d := MemLp.coeFn_toLp _

lemma sum_bound (d : ℝ) (z : ℕ×ℕ) (x : G) : ‖summand d z x‖ ≤ 2*weight z^(1+d) := by
  have h : ‖aTerm d z‖ ≤ weight z^(1+d) := by
    unfold aTerm
    split_ifs <;> simp [Real.norm_of_nonneg (rpow_nonneg (weight_nonneg _) _),rpow_nonneg (weight_nonneg z) _]
  exact (norm_sub_le ..).trans (by linarith only [majorant d z x,h])

lemma uniform {d : ℝ} (hd : 0 < d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x : G, |(∑ z ∈ window N,summand d z x)-centered d x| < ε := by
  have h := Metric.tendstoUniformly_iff.mp (tendstoUniformly_tsum ((summable_weights hd).mul_left 2)
    (sum_bound d)) ε he
  filter_upwards [window_limit.eventually h] with N hN x
  have eq : ∑' z,summand d z x=centered d x := (summable_term hd x).tsum_sub (summable_center hd)
  simpa only [Real.dist_eq,eq,abs_sub_comm] using hN x

lemma triangle_eq (N : ℕ) (d : ℝ) (x : G) :
    ∑ z ∈ triangle N,summand d z x=∑ z ∈ window N,summand d z x := by
  have sub : triangle N ⊆ window N := by
    rintro ⟨u,b⟩ h
    obtain ⟨huv,hp⟩ := mem_filter.mp h
    obtain ⟨hu,hb⟩ := mem_product.mp huv
    obtain ⟨hu',huN⟩ := mem_Icc.mp hu
    obtain ⟨hb',hbN⟩ := mem_Icc.mp hb
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,hp⟩
  apply sum_subset sub
  rintro ⟨u,b⟩ h hn
  have hp := (mem_filter.mp h).2
  by_cases prim : primitive (u,b)
  · have hU : u%2=1 := prim.1
    have hB : b%2=1 := prim.2.1
    have eq : b=1 := by
      by_contra ne
      exact hn (ThetaHardyEndpointTriangles.mem.mpr ⟨by change 0<u;omega,by change 2≤b;omega,hp⟩)
    subst b
    simp [summand,ThetaHardyPowerFunction.term,aTerm,prim,cylindrical,ThetaProfiniteUnits.cylinder,rowSign]
  · simp [summand,ThetaHardyPowerFunction.term,aTerm,prim]

lemma atom_ae {d : ℝ} {N : ℕ} {z : ℕ×ℕ} (hz : z∈triangle N) :
    (fun x => (multiplier d (z.1*z.2) • atom z : H) x) =ᵐ[haar] summand d z := by
  obtain ⟨u,b⟩ := z
  obtain ⟨up,bp,_⟩ := ThetaHardyEndpointTriangles.mem.mp hz
  change 0 < u at up
  change 2 ≤ b at bp
  filter_upwards [Lp.coeFn_smul (multiplier d (u*b)) (atom (u,b)),Lp.coeFn_smul (weight (u,b))
    (lift b (fun n => (ThetaRowCorrelations.wave n b u : ℝ))),lift_ae b (fun n => (ThetaRowCorrelations.wave n b u : ℝ))]
    with x hx ha he
  rw [hx]
  change multiplier d (u*b)*atom (u,b) x=_
  rw [show atom (u,b) x=weight (u,b)*lift b (fun n => (ThetaRowCorrelations.wave n b u:ℝ)) x from ha,he]
  let n := (projection b x : ZMod b.factorial).val
  have hc : n.Coprime b := (ZMod.val_coe_unit_coprime (projection b x)).coprime_dvd_right (Nat.dvd_factorial (by omega) le_rfl)
  have scale : multiplier d (u*b)*weight (u,b)=weight (u,b)^(1+d) := by
    rw [add_comm 1 d,Real.rpow_add_one (by unfold weight;positivity)]
    rfl
  change multiplier d (u*b)*(weight (u,b)*(ThetaRowCorrelations.wave n b u:ℝ))=_
  rw [←mul_assoc,scale]
  by_cases prim : primitive (u,b)
  · simp [summand,ThetaHardyPowerFunction.term,aTerm,prim,show b≠1 by omega,cylindrical,ThetaProfiniteUnits.cylinder,n,
      rowSign,ThetaRowCorrelations.wave,hc,prim.1,prim.2.1,prim.2.2,mul_comm]
  · have hh : ¬(n.Coprime b ∧ b%2=1 ∧ u%2=1 ∧ u.Coprime b) := fun h => prim ⟨h.2.2.1,h.2.1,h.2.2.2⟩
    simp [summand,ThetaHardyPowerFunction.term,aTerm,prim,ThetaRowCorrelations.wave,hh]

lemma smooth_ae (d : ℝ) (N : ℕ) :
    (fun x => smooth d N x) =ᵐ[haar] (fun x => ∑ z ∈ window N,summand d z x) := by
  rw [smooth,layers]
  filter_upwards [Lp.coeFn_fun_finsetSum (triangle N) (fun z => multiplier d (z.1*z.2) • atom z),
    (eventually_all_finset (triangle N)).mpr (fun _ hz => atom_ae (d:=d) hz)] with x hx h
  rw [hx,←triangle_eq]
  exact sum_congr rfl h

theorem to_mark {d : ℝ} (hd : 0 < d) : Tendsto (smooth d) atTop (𝓝 (markL2 hd)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [uniform hd (half_pos he)] with N h
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply ae_bound (half_pos he).le
  filter_upwards [Lp.coeFn_sub (smooth d N) (markL2 hd),smooth_ae d N,coe_mark hd] with x hx hs hm
  simpa only [hx,Pi.sub_apply,hs,hm,Real.norm_eq_abs] using (h x).le

#print axioms smooth_ae
#print axioms to_mark
end Arxiv.«2501.03234».ThetaHardyEndpointWeights
