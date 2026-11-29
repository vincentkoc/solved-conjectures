import ThetaJointHardyFrequencies
import ThetaDyadicHardyValues

/-! Any residual interval persists inside either sharp quadratic Hardy band on every reduced dyadic class. -/
noncomputable section
open Filter Set Topology Real
namespace Arxiv.«2501.03234».ThetaJointPrimeExcursions
open ThetaHardyQuadraticPrimeBands ThetaHardySpecialDoubleResidues ThetaJointHardyFrequencies
open ThetaHardyPowerFunction ThetaHardyPowerReflection ThetaPrimeLaw ThetaNaturalPrimeMeans ThetaPrimeMeanSquare
open ThetaCharacterPrimeMeans ThetaProfiniteUnits

def frequency (q r : ℕ) (d : ℝ) (I J : Set ℝ) := fraction q r (fun _ : Fin 1 => d) (fun _ => I) J

lemma fixed (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d) {I J : Set ℝ} (oI : IsOpen I) (oJ : IsOpen J)
    (cI : (frontier I).Countable) (cJ : (frontier J).Countable) (j : J.Nonempty)
    {x : G} (h : mark d x∈I) {k r : ℕ} (hr : r.Coprime (2^k)) (hlt : r<2^k) :
    ∃ V : ℝ,0<V ∧ Tendsto (frequency (2^k) r d I J) atTop (𝓝 V) := by
  obtain ⟨F,hF⟩ := exists_haar_representative hAP ThetaPrimeLaw.residual_approximable
  obtain ⟨z,hz,hm⟩ := ThetaDyadicHardyValues.attainable hAP hr hlt hd oI h
  have hq : 0<2^k := by positivity
  let D : Fin 1 → ℝ := fun _ => d
  have hD (i : Fin 1) : 0<D i := hd
  have P := ThetaJointHardyFrequencies.positive_iff (r:=r) hAP hF hq hD (fun _ => oI) oJ
  exact ⟨_,P.mpr ⟨j,z,hz,fun _ => hm⟩,ThetaJointHardyFrequencies.limit hAP hF hq hlt hr hD
    (fun _ => oI.measurableSet) oJ.measurableSet (fun _ => cI) cJ⟩

lemma band_frontier {d ε : ℝ} (hd : 0<d) (c : ℝ) (he : 0<ε) : (frontier (band d c ε)).Countable := by
  have h : (c-ε)/d^2<(c+ε)/d^2 := (div_lt_div_iff_of_pos_right (sq_pos_of_pos hd)).mpr (by linarith)
  rw [band,frontier_Ioo h]
  exact (countable_singleton _).insert _

theorem original (hAP : ProgressionMangoldt) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ {k r : ℕ}, r.Coprime (2^k) → r<2^k →
      ∀ a b : ℝ,a<b → ∃ A B : ℝ,0<A ∧ 0<B ∧
        Tendsto (frequency (2^k) r d (band d constant ε) (Ioo a b)) atTop (𝓝 A) ∧
        Tendsto (frequency (2^k) r d (band d (-constant) ε) (Ioo a b)) atTop (𝓝 B) := by
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp positive ε hε,Metric.tendsto_nhds.mp negative ε hε] with d hd hp hm
  change 0<d at hd
  intro k r hr hlt a b hab
  have cJ : (frontier (Ioo a b)).Countable := by rw [frontier_Ioo hab];exact (countable_singleton _).insert _
  have j := Set.nonempty_Ioo.mpr hab
  have P : mark d 1∈band d constant ε := (band_iff hd).mpr (by simpa [Real.dist_eq] using hp)
  have M : mark d opposite∈band d (-constant) ε := (band_iff hd).mpr (by simpa [Real.dist_eq] using hm)
  obtain ⟨A,hA,tA⟩ := fixed hAP hd isOpen_Ioo isOpen_Ioo (band_frontier hd _ hε) cJ j P hr hlt
  obtain ⟨B,hB,tB⟩ := fixed hAP hd isOpen_Ioo isOpen_Ioo (band_frontier hd _ hε) cJ j M hr hlt
  exact ⟨A,B,hA,hB,tA,tB⟩

#print axioms fixed
#print axioms original
end Arxiv.«2501.03234».ThetaJointPrimeExcursions
