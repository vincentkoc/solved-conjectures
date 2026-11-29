import ThetaHaarAtomMarkers

/-! Bounded factorial-period approximants to a single atom event in the residual law. -/
namespace Arxiv.«2501.03234».ThetaAtomEventCylinders
open Filter Topology MeasureTheory Set ThetaProfiniteUnits ThetaPrimeLaw ThetaHaarAtomMarkers ThetaPeriodMeans
noncomputable section

def atom (F : G →₁[haar] ℝ) (a : ℝ) := {x : G | F x=a}.indicator (fun _ => (1:ℝ))

theorem integrable (F : G →₁[haar] ℝ) (a : ℝ) : Integrable (atom F a) haar :=
  (integrable_const _).indicator (measurableSet_eq_fun (Lp.stronglyMeasurable F).measurable measurable_const)

theorem mass (F : G →₁[haar] ℝ) (a : ℝ) : (∫ x,atom F a x ∂haar)=(haarLaw F : Measure ℝ).real {a} := by
  have m := (Lp.stronglyMeasurable F).measurable
  calc _ = haar.real {x : G | F x=a} := integral_indicator_one (measurableSet_eq_fun m measurable_const)
       _ = _ := by change _=((Measure.map (fun x => F x) haar) {a}).toReal;rw [Measure.map_apply m (measurableSet_singleton a)];rfl

private def clip (x : ℝ) := min 1 (max 0 x)
private theorem bounds (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem approximate {f : ℕ → ℝ} {F : G →₁[haar] ℝ} (hF : Represents f F) (a : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℕ,∃ g : ℕ → ℝ,OnMod T.factorial g ∧ (∀ n,0 ≤ g n ∧ g n ≤ 1) ∧
      (∫ x,|atom F a x-cylinder T g x| ∂haar) ≤ ε := by
  classical
  obtain ⟨T,b,hb,h⟩ := ThetaHaarAtomMarkers.approximate hF {a} he
  let g := fun n => 1-clip (b n)
  have h₁ (n : ℕ) : 0 ≤ g n ∧ g n ≤ 1 := ⟨sub_nonneg.mpr (bounds _).2,sub_le_self _ (bounds _).1⟩
  have pt (x : G) : |atom F a x-cylinder T g x| ≤ |marker F {a} x-cylinder T b x| := by
    change |atom F a x-(1-clip (cylinder T b x))| ≤ _
    by_cases e : F x=a <;> simp only [atom,marker,Set.indicator,Finset.mem_singleton,Set.mem_ofPred_eq,e,not_true_eq_false,not_false_eq_true,if_false,if_true,clip] <;> grind
  have ic (v : ℕ → ℝ) : Integrable (cylinder T v) haar := (continuous_cylinder T v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have im : Integrable (marker F {a}) haar := (integrable_const (1:ℝ)).indicator (((Lp.stronglyMeasurable F).measurable (Finset.measurableSet ({a}:Finset ℝ))).compl)
  exact ⟨T,g,fun n => by simp only [g,hb n],h₁,(integral_mono ((integrable F a).sub (ic g)).abs (im.sub (ic b)).abs pt).trans h⟩

#print axioms mass
#print axioms approximate
end
end Arxiv.«2501.03234».ThetaAtomEventCylinders
