# Sampling a hidden hyperplane in a random binary sumset

Let \(A\) contain each point of \(\mathbb F_2^d\) independently with probability \(p_d\). Write \(Z\) for the number of distinct affine hyperplanes contained in \(A+A\). When \(Z>0\), choose one of these hyperplanes uniformly and draw \(h\) independent uniform points from it. The observer knows \(A\) and sees the points. Write \(V_h(A)\) for the total variation distance between this law and \(h\) independent uniform points drawn from the whole space. The same hidden hyperplane supplies every point. [Finite tuple laws](sumset-hidden-hyperplanes/Green51PhysicalSampleMeasures.lean)

Put \(\lambda_d=(2^d-1)(1-p_d^2)^{2^{d-1}}\), the expected number of missing nonzero sums. Suppose \((\lambda_d-d)/\sqrt d\to x\) and \(h_d/\sqrt d\to t>0\). For each \(0<\delta<1\),
\[
\Pr\!\left(V_{h_d}(A)>\delta\mid Z>0\right)
\longrightarrow 1-\frac{\Phi(-x-t)}{\Phi(-x)} .
\]
Here \(\Phi\) is the standard normal distribution function. The limit is the same at every interior cutoff, so the conditional distance concentrates at zero and one. At \(x=0\) and \(h_d=\lfloor\sqrt d\rfloor\), the mass at one is \(1-2\Phi(-1)\), about \(0.6827\). Every fixed offset is attainable. [Critical probabilities](sumset-hidden-hyperplanes/Green51HiddenQueryLimit.lean) · [Midpoint and calibration](sumset-hidden-hyperplanes/Green51HiddenDetectionLaw.lean)

The tuple likelihood relative to ambient sampling is \(2^h\) times the fraction of surviving hyperplanes containing the tuple. Distinct binary hyperplanes meet in at most a quarter of the space. Counting the first and second moments gives
\[
  1-\frac{Z}{2^h}\le V_h(A),\qquad
  4V_h(A)^2\le\frac{2^h-1}{Z}.
\]
These inequalities locate the sampling transition from the actual multiplicity in \(A+A\). If \(A+A\) misses a point, every pair of surviving hyperplanes meets in exactly a quarter of the space. The squared likelihood error averaged over ambient tuples then equals \((2^h-1)/Z\). [Finite bounds](sumset-hidden-hyperplanes/Green51HiddenPlaneSeparation.lean) · [Exact squared error](sumset-hidden-hyperplanes/Green51PhysicalHyperplaneVariance.lean)

There is an exact rank formula as well. Take \(D=(A+A)^c\ne\varnothing\), choose \(w\in D\), and let \(U\) be the linear span of \(D-w\). For \(h\ge1\), draw \(h-1\) independent uniform ambient vectors \(v_i\). Then
\[
 V_h(A)=\mathbb E\!\left[2^{\dim(U+\langle v_1,\ldots,v_{h-1}\rangle)-d}\right].
\]
All admissible normals annihilate \(U\). On any tuple admitted by at least one hyperplane the likelihood is at least one. For ambient sampling, write the tuple as its first point and its independent differences. The test for zero likelihood asks whether the first point minus \(w\) lies in the span in the display. Averaging over the first point gives the formula. [Support criterion](sumset-hidden-hyperplanes/Green51AffineQueryRanks.lean) · [Physical rank formula](sumset-hidden-hyperplanes/Green51HyperplaneQueryDistance.lean)

Finite enumeration checked 91,572 individual tuple probabilities across 384 omission-set and sample-size cases. Fulman and Goldstein study the rank distribution for random matrices over finite fields. Here the initial span is determined by the missing labels of the observed sumset, and all observations come from a single randomly selected surviving hyperplane. The pinned Green 51 and Green 53 extremal conjectures remain open. [Fulman and Goldstein](https://doi.org/10.1214/13-AOP889)

Independent qualification checked 451 notebook source hashes and 454 kernel objects. There were 422 prior dependency-closed receipts and 32 fresh checks, including both pinned host modules and the literal comparison. The 20 new modules matched independently compiled objects byte for byte. All 61 new declarations and 1507 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" namespace Green51HiddenFlatSampling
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
~~~
