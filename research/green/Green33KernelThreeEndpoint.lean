import Green33RobustQuotientExtraction
import Green33SmallKernelFloor

/-! Equivalence of the fixed-kernel endpoint with the pinned Green 33 predicate. -/
open Finset Filter Green33LayerSlides Green33SlideFloor Green33SlideConcentration
open Green33StrictReduction Green33RobustLifts Green33ApproximateCovers
open scoped Pointwise Topology
namespace Green33RobustKernel

private theorem scaled_three : Real.sqrt (8/3)*Real.sqrt 3=2*Real.sqrt 2 := by
  rw [Real.sqrt_div (by norm_num : (0:ℝ)≤8),div_mul_cancel₀ _ (by positivity),
    show (8:ℝ)=4*2 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
  norm_num

/-- Exact strict coverage after every shift, with the size measured
in the cyclic group of order 3m. -/
def StrictThreeEndpoint : Prop :=
  ∃ m : ℕ → ℕ+, Tendsto (fun i => (m i).val) atTop atTop ∧
    ∃ T : ∀ i, Finset (ZMod (m i*(3 : ℕ+)).val),
      Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt (3*(m i : ℝ))) atTop (𝓝 (Real.sqrt (8/3))) ∧
      ∀ i h, StrictCover (displaced (projection (m i) 3) (T i) h)

/-- Only the mean ordinary coverage of the shifted sets must tend to one. -/
def MeanThreeEndpoint : Prop :=
  ∃ m : ℕ → ℕ+, Tendsto (fun i => (m i).val) atTop atTop ∧
    ∃ T : ∀ i, Finset (ZMod (m i*(3 : ℕ+)).val),
      Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt (3*(m i : ℝ))) atTop (𝓝 (Real.sqrt (8/3))) ∧
      Tendsto (fun i => meanCoverage (projection (m i) 3) (T i)) atTop (𝓝 1)

private theorem strict_mean {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ+}
    (π : H →+ ZMod m) (T : Finset H) (strict : ∀ h, StrictCover (displaced π T h)) :
    meanCoverage π T=1 := by
  rw [←mean_expect]
  have all (h : ZMod m → π.ker) : coverage π T h=1 := by
    have cover : displaced π T h+displaced π T h=univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨a,ha,b,hb,_,rfl⟩ := strict h x
      exact add_mem_add ha hb
    simp [coverage,cover]
  simp only [all,Fintype.expect_const]

theorem strict_three_mean : StrictThreeEndpoint → MeanThreeEndpoint := by
  rintro ⟨m,grow,T,size,strict⟩
  exact ⟨m,grow,T,size,tendsto_const_nhds.congr fun i => (strict_mean _ _ (strict i)).symm⟩

private theorem green_strict_three : OrdinaryLimit → StrictThreeEndpoint := by
  intro green
  obtain ⟨m,grow,T,q,strict⟩ := kernel_three_of_green green
  have sc := change_scale (l:=atTop) m (fun i => ((T i).card : ℝ)) 3 (by norm_num) (Real.sqrt (8/3))
  rw [scaled_three] at sc
  exact ⟨m,grow,T,sc.mpr q,strict⟩

/-- The literal Green predicate is equivalent to the fixed order-three
endpoint even under a mean ordinary coverage hypothesis alone. -/
theorem green_iff_mean_three : OrdinaryLimit ↔ MeanThreeEndpoint := by
  refine ⟨fun g => strict_three_mean (green_strict_three g),?_⟩
  rintro ⟨m,grow,T,size,mean⟩
  have q := (change_scale m (fun i => ((T i).card : ℝ)) 3 (by norm_num) _).mp size
  rw [scaled_three] at q
  have out := kernel_three_quotient m (fun i => projection (m i) 3) (fun i => onto _ _)
    (fun i => kernel_order (m i) 3) T grow q mean
  exact green_iff_approximate_strict.mpr ⟨m,grow,_,out⟩

theorem green_iff_strict_three : OrdinaryLimit ↔ StrictThreeEndpoint :=
  ⟨green_strict_three,fun h => green_iff_mean_three.mpr (strict_three_mean h)⟩
#print axioms strict_three_mean
#print axioms green_iff_mean_three
#print axioms green_iff_strict_three

end Green33RobustKernel
