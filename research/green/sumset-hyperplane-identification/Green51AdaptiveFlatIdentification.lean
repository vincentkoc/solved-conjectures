import Green51MeanIdentificationProbability

/-! # Identifying a hidden hyperplane by sampling its points -/

open scoped Pointwise

namespace Green51AdaptiveFlatIdentification
open Filter Finset Real Green53BasisHoles Green51HiddenFlatSampling Green51FlatMultiplicityLaw Green51GaussianPlaneWindow Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51ConditionalPlaneRanks
open scoped Pointwise Topology Classical

private noncomputable def unitParameter (q : ℝ) : Set.Icc (0:ℝ) 1 :=
  if h : q∈Set.Icc (0:ℝ) 1 then ⟨q,h⟩ else ⟨0,by constructor <;> norm_num⟩

theorem original (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1) {x : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget 1 n)/sqrt (flatTarget 1 n)) atTop (𝓝 x))
    (c : ℕ) : Tendsto (fun n => jointSuccess n c (p n)/present n 1 (p n)) atTop (𝓝 (rankLimit c)) := by
  have eq := valid.mono fun n hn => show (unitParameter (p n):ℝ)=p n by simp [unitParameter,hn]
  have ans := mean_identification c (fun n => unitParameter (p n)) (center.congr' (eq.mono fun n h => by simp only [h]))
  exact ans.congr' (eq.mono fun n h => by simp only [h])

theorem adaptive_probability (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1) {x : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget 1 n)/sqrt (flatTarget 1 n)) atTop (𝓝 x))
    (c : ℕ) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun n => mistakes n c (p n) ε/present n 1 (p n)) atTop (𝓝 0) := by
  have eq := valid.mono fun n hn => show (unitParameter (p n):ℝ)=p n by simp [unitParameter,hn]
  have ans := conditional_mistakes c ep (fun n => unitParameter (p n)) (center.congr' (eq.mono fun n h => by simp only [h]))
  exact ans.congr' (eq.mono fun n h => by simp only [h])

theorem bayes {n h : ℕ} (hp : 0< h) (A : Finset (Cube (n+2))) (pos : 0< contained 1 A) {w : Cube (n+2)} (hw : w∉A+A) :
    (∃ g : (Fin h → Cube (n+2)) → ↥(surviving A),
      (correct (votes (fun S : ↥(surviving A) => S.val)) g:ℝ)/((contained 1 A:ℝ)*(2*(2:ℝ)^n)^h)=physicalOptimum h A) ∧
    physicalOptimum h A=(2:ℝ)^h/(contained 1 A:ℝ)*(1-distance h A) :=
  ⟨(physical_decoder h A pos).2,physical_identity hp A pos hw⟩

theorem finite {n : ℕ} (c : ℕ) (A : Finset (Cube (n+2))) (live : 0< contained 1 A) {w : Cube (n+2)} (hw : w∉A+A) :
    contained 1 A+1=2^bits A ∧ physicalUnique (bits A+c) A=finiteProduct c (bits A-1) := by
  refine ⟨?_,adaptive_score c A live hw⟩
  rw [observable_dimension A hw,normal_population A hw]

end Green51AdaptiveFlatIdentification

#print axioms Green51AdaptiveFlatIdentification.original
#print axioms Green51AdaptiveFlatIdentification.adaptive_probability
#print axioms Green51AdaptiveFlatIdentification.bayes
#print axioms Green51AdaptiveFlatIdentification.finite
