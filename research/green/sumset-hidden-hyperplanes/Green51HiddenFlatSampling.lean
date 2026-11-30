import Green51HyperplaneQueryDistance
import Green51HiddenDetectionLaw

/-! # Repeated sampling from one hidden hyperplane of the original sumset -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Filter Finset Real Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51GaussianPlaneWindow
open scoped Topology Pointwise

private noncomputable def unitParameter (q : ℝ) : Set.Icc (0:ℝ) 1 := if u : q∈Set.Icc (0:ℝ) 1 then ⟨q,u⟩ else ⟨0,by constructor <;> norm_num⟩

theorem original (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1) (h : ℕ → ℕ)
    {x t δ : ℝ} (tp : 0< t) (dp : 0<δ) (dl : δ<1)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget 1 n)/sqrt (flatTarget 1 n)) atTop (𝓝 x))
    (samples : Tendsto (fun n => (h n:ℝ)/sqrt (flatTarget 1 n)) atTop (𝓝 t)) :
    Tendsto (fun n => farMass n (h n) (p n) δ/present n 1 (p n)) atTop (𝓝 (1-normalCDF (-t-x)/normalCDF (-x))) := by
  have eq := valid.mono fun n u => show (unitParameter (p n):ℝ)=p n by simp [unitParameter,u]
  have e := conditional_detection (fun n => unitParameter (p n)) h tp dp dl (center.congr' (eq.mono fun n u => by simp only [u])) samples
  exact e.congr' (eq.mono fun n u => by simp only [u])

theorem finite_sample {n : ℕ} (h : ℕ) (A : Finset (Cube (n+2))) (pos : 0< contained 1 A)
    {w : Cube (n+2)} (hw : w∉A+A) :
    (1-(contained 1 A:ℝ)/(2:ℝ)^h≤ distance h A ∧ 4*(distance h A)^2≤((2:ℝ)^h-1)/(contained 1 A:ℝ)) ∧
    squareError (fun a : Fin h → Cube (n+2) => likelihood (fun i : ↥(surviving A) => i.val) a)=
      ((2:ℝ)^h-1)/(contained 1 A:ℝ) :=
  ⟨physical_bounds h A pos,physical_chi_square h A pos hw⟩

theorem rank_readout {n : ℕ} (h : ℕ) (A : Finset (Cube (n+2))) (pos : 0< contained 1 A)
    {w : Cube (n+2)} (hw : w∉A+A) :
    distance (h+1) A=(∑ u : Fin h → Cube (n+2),(2:ℝ)^(Module.finrank (ZMod 2) (joined (A+A)ᶜ w u)))/
      (2:ℝ)^((n+2)*(h+1)) := physical_rank_average h A pos hw

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.original
#print axioms Green51HiddenFlatSampling.finite_sample
#print axioms Green51HiddenFlatSampling.rank_readout
