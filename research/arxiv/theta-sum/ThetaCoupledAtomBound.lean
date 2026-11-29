import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! Near-diagonal self-couplings detect mass outside every finite set of atoms. -/
namespace Arxiv.«2501.03234».ThetaCoupledAtomBound
open Filter Topology MeasureTheory Metric Set
noncomputable section

theorem punctured (ν : Measure ℝ) [IsFiniteMeasure ν] (a : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ν.real (closedBall a r \ {a}) < ε := by
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r];positivity
  have H := (tendsto_measure_cthickening (μ:=ν) (s:={a}) ⟨1,zero_lt_one,by finiteness⟩).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  rw [isClosed_singleton.closure_eq] at H
  have T := ((ENNReal.tendsto_toReal (measure_ne_top ν {a})).comp H).sub (tendsto_const_nhds (x:=ν.real {a}))
  have Z : Tendsto (fun n : ℕ => ν.real (closedBall a (r n) \ {a})) atTop (𝓝 0) := by
    change Tendsto _ atTop (𝓝 (ν.real {a}-ν.real {a})) at T
    rw [sub_self] at T
    apply T.congr (fun n => ?_)
    rw [measureReal_sdiff (singleton_subset_iff.mpr (mem_closedBall_self (hr n).le)) (measurableSet_singleton a)]
    change (ν (cthickening (r n) {a})).toReal-_=_
    rw [cthickening_singleton _ (hr n).le];rfl
  obtain ⟨i,hi⟩ := (Z.eventually_lt_const he).exists
  exact ⟨r i,hr i,hi⟩

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : Ω → ℝ} {Y : ι → Ω → ℝ} {l : Filter ι} [l.NeBot]

def moved (X Y : Ω → ℝ) (a : ℝ) := {w | X w=a ∧ X w≠Y w}

omit [l.NeBot] in
theorem single (hY : ∀ i, ∀ s : Set ℝ, MeasurableSet s → P.real (Y i ⁻¹' s)=ν.real s)
    (near : ∀ r : ℝ, 0 < r → Tendsto (fun i => P.real {w | r < dist (X w) (Y i w)}) l (𝓝 0))
    (a : ℝ) : Tendsto (fun i => P.real (moved X (Y i) a)) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun x hx => Eventually.of_forall (fun _ => hx.trans_le measureReal_nonneg)
  · intro ε he
    obtain ⟨r,hr,small⟩ := punctured ν a (half_pos he)
    filter_upwards [(near r hr).eventually_lt_const (half_pos he)] with i hi
    let s := closedBall a r \ {a}
    have hs : MeasurableSet s := measurableSet_closedBall.diff (measurableSet_singleton a)
    have sub : moved X (Y i) a ⊆ {w | r < dist (X w) (Y i w)} ∪ Y i ⁻¹' s := by
      rintro w ⟨e,ne⟩;by_cases h : r < dist (X w) (Y i w)
      · exact Or.inl h
      · refine Or.inr ⟨?_,?_⟩
        · change dist (Y i w) a ≤ r
          rw [←e,dist_comm];exact le_of_not_gt h
        · exact fun z => ne (e.trans z.symm)
    have E := (measureReal_mono (μ:=P) sub).trans (measureReal_union_le _ _)
    rw [hY i s hs] at E
    exact E.trans_lt (by dsimp only [s];linarith)

theorem finite (hX : ∀ s : Set ℝ, MeasurableSet s → P.real (X ⁻¹' s)=ν.real s)
    (hXm : Measurable X)
    (hY : ∀ i, ∀ s : Set ℝ, MeasurableSet s → P.real (Y i ⁻¹' s)=ν.real s)
    (near : ∀ r : ℝ, 0 < r → Tendsto (fun i => P.real {w | r < dist (X w) (Y i w)}) l (𝓝 0))
    {c : ℝ} (hc : ∀ᶠ i in l,c ≤ P.real {w | X w≠Y i w}) (s : Finset ℝ) :
    ν.real s+c ≤ 1 := by
  have H := tendsto_finsetSum s (fun a _ => single hY near a)
  simp only [Finset.sum_const_zero] at H
  have T := (tendsto_const_nhds (x:=1-ν.real s)).add H
  rw [add_zero] at T
  suffices c ≤ 1-ν.real s by linarith
  apply ge_of_tendsto T
  filter_upwards [hc] with i hi
  have sub : {w | X w≠Y i w} ⊆ (X ⁻¹' (s:Set ℝ))ᶜ ∪ (⋃ a∈s,moved X (Y i) a) := by
    intro w h;by_cases ha : X w∈s
    · exact Or.inr (mem_iUnion₂.mpr ⟨X w,ha,rfl,h⟩)
    · exact Or.inl ha
  have E := (hi.trans (measureReal_mono sub)).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub (hXm s.measurableSet),hX s s.measurableSet] at E
  exact E.trans (add_le_add_right (measureReal_biUnion_finset_le s (fun a => moved X (Y i) a)) _)

#print axioms punctured
#print axioms single
#print axioms finite
end
end Arxiv.«2501.03234».ThetaCoupledAtomBound
