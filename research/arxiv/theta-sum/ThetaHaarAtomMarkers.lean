import ThetaCoprimeHaarTests
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Finite sets of residual values can be marked in Haar mean by fixed-period cylinders. -/
namespace Arxiv.«2501.03234».ThetaHaarAtomMarkers
open Filter Topology Set Metric MeasureTheory ThetaProfiniteUnits ThetaPrimeLaw ThetaPeriodMeans
noncomputable section

def marker (F : G →₁[haar] ℝ) (s : Finset ℝ) := {x : G | F x∉s}.indicator (fun _ => (1:ℝ))

theorem measurable (F : G →₁[haar] ℝ) (s : Finset ℝ) : Measurable (marker F s) :=
  measurable_const.indicator (((Lp.stronglyMeasurable F).measurable s.measurableSet).compl)

private def bump (s : Set ℝ) (n : ℕ) (x : ℝ) := min ((n:ℝ)*infDist x s) 1

private theorem lipschitz (s : Set ℝ) (n : ℕ) : LipschitzWith (n:NNReal) (bump s n) := by
  apply LipschitzWith.min_const
  apply LipschitzWith.of_dist_le_mul;intro x y
  rw [Real.dist_eq,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [one_mul,NNReal.coe_one,Real.dist_eq] using (lipschitz_infDist_pt (s:=s)).dist_le_mul x y

theorem approximate {f : ℕ → ℝ} {F : G →₁[haar] ℝ} (hF : Represents f F)
    (s : Finset ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℕ,∃ g : ℕ → ℝ,OnMod T.factorial g ∧ (∫ x,|marker F s x-cylinder T g x| ∂haar) ≤ ε := by
  classical
  by_cases empty : s=∅
  · subst s;exact ⟨0,fun _ => 1,fun _ => rfl,by simpa [marker,ThetaProfiniteUnits.cylinder] using he.le⟩
  have ne : (s : Set ℝ).Nonempty := Finset.coe_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  let φ := bump (s : Set ℝ)
  let err (n : ℕ) (x : G) := |marker F s x-φ n (F x)|
  have pt (x : G) : ∀ᶠ n : ℕ in atTop,err n x=0 := by
    by_cases hx : F x∈s
    · exact Eventually.of_forall fun n => by simp [err,marker,φ,bump,hx,infDist_zero_of_mem (s:=(s:Set ℝ)) hx]
    · have pos := (s.finite_toSet.isClosed.notMem_iff_infDist_pos ne).mp hx
      filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (1/infDist (F x) s)] with n hn
      have ge := (div_le_iff₀ pos).mp hn
      simp [err,marker,φ,bump,hx,min_eq_right ge]
  have bd (n : ℕ) (x : G) : |err n x| ≤ 1 := by
    have hφ : 0 ≤ φ n (F x) := le_min (mul_nonneg (Nat.cast_nonneg _) infDist_nonneg) zero_le_one
    have u : φ n (F x) ≤ 1 := min_le_right _ _
    by_cases hx : F x∈s <;> simp only [err,abs_abs,marker,Set.indicator,Set.mem_ofPred_eq,hx,not_false_eq_true,not_true_eq_false,if_false,if_true,zero_sub,abs_neg] <;> rw [abs_le] <;> constructor <;> linarith
  have T : Tendsto (fun n => ∫ x,err n x ∂haar) atTop (𝓝 0) := by
    rw [←integral_zero (α:=G) (G:=ℝ) (μ:=haar)]
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · intro n
      exact ((measurable F s).sub ((lipschitz _ n).continuous.measurable.comp (Lp.stronglyMeasurable F).measurable)).abs.aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Eventually.of_forall fun x => (Real.norm_eq_abs _).symm.trans_le (bd n x)
    · exact Eventually.of_forall fun x => tendsto_const_nhds.congr' ((pt x).mono fun _ h => h.symm)
  obtain ⟨n,hn⟩ := (T.eventually_lt_const (half_pos he)).exists
  obtain ⟨Y,H,E⟩ := ThetaConditionalHaar.composed hF (lipschitz (s:Set ℝ) n)
  obtain ⟨T,g,hg,_,ha⟩ := H (ε/2) (half_pos he)
  have I : Integrable (err n) haar := (integrable_const (1:ℝ)).mono' (by
    exact ((measurable F s).sub ((lipschitz _ n).continuous.measurable.comp (Lp.stronglyMeasurable F).measurable)).abs.aestronglyMeasurable)
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).symm.trans_le (bd n x))
  have Ic : Integrable (cylinder T g) haar := (continuous_cylinder T g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have J : Integrable (fun x => |Y x-cylinder T g x|) haar := ((L1.integrable_coeFn Y).sub Ic).abs
  have Im : Integrable (marker F s) haar := (integrable_const (1:ℝ)).indicator (((Lp.stronglyMeasurable F).measurable s.measurableSet).compl)
  have K : Integrable (fun x => |marker F s x-cylinder T g x|) haar := (Im.sub Ic).abs
  refine ⟨T,g,hg,?_⟩
  calc _ ≤ ∫ x,err n x+|Y x-cylinder T g x| ∂haar := by
         apply integral_mono_ae K (I.add J)
         filter_upwards [E] with x hx;simp only [Pi.add_apply];rw [hx];exact abs_sub_le ..
       _ ≤ ε := by rw [integral_add I J];linarith only [hn,ha]

#print axioms approximate
end
end Arxiv.«2501.03234».ThetaHaarAtomMarkers
