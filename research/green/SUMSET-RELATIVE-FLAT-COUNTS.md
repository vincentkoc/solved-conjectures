# Relative concentration of affine flats in a random binary sumset

Let \(A\) contain each point of \(\mathbb F_2^d\) independently with probability \(p_d\). Fix \(r\ge1\). Let \(Z\) count the distinct affine codimension-\(r\) flats contained in \(A+A\), let \(F_{d,r}\) count all such flats in the ambient space, and let \(K\) count the nonzero elements missing from \(A+A\). Write \(u=1-2^{-r}\), \(\lambda_d=(2^d-1)(1-p_d^2)^{2^{d-1}}\) and \(c_r=r\log 2/(-\log u)\).

Suppose \((\lambda_d-c_r d)/\sqrt{c_r d}\to x\in\mathbb R\). For every \(\varepsilon>0\),
\[
\Pr\!\left(\left.\left|\frac{Z}{F_{d,r}u^K}-1\right|\ge\varepsilon\,\right|\, Z>0\right)\longrightarrow 0 .
\]
Every real offset \(x\) is attainable. The predictor uses the omission count observed in the same realization of \(A\). [Conditional count](sumset-relative-flat-counts/Green51AffineFlatCountConcentration.lean) · [Original Bernoulli event](sumset-relative-flat-counts/Green51PhysicalRelativeFlats.lean)

There is also an unscaled correction to the positive-part Gaussian count law. Set \(S(k)=2^{r(d-r)}u^k\) and
\[
L_r=\log\!\left(\frac{2^{r(r+1)}}{\prod_{i=0}^{r-1}(2^r-2^i)}\right).
\]
The residual \(\log(1+Z)-\log\max(1,S(K))\) differs from \(L_r\mathbf 1_{\{Z>0\}}\) by a quantity tending to zero in probability. Its limiting mass is \(\Phi(-x)\) at \(L_r\) and \(1-\Phi(-x)\) at zero. For hyperplanes at the midpoint, every threshold strictly between zero and \(\log 4\) has limiting exceedance probability \(1/2\). [Two-atom limit](sumset-relative-flat-counts/Green51TwoAtomMultiplicity.lean) · [Order of the output group](sumset-relative-flat-counts/Green51BinaryAutomorphismOrder.lean)

## Finite count

Draw \(k\) independent uniform points of the ambient space and count the flats avoiding the sample. Their mean is \(F_{d,r}u^k\). When \(S(k)\ge1\), the variance divided by the square of this mean is at most \(r2^{r^2}S(k)^{-1/r}\). To see this, take the graphs of linear maps from \(\mathbb F_2^{d-r}\) to \(\mathbb F_2^r\). The affine group acts transitively on all codimension-\(r\) carriers. At a fixed sample, averaging the normalized graph count over changes of affine coordinates gives the normalized count of all carriers. Jensen's inequality transfers the graph variance estimate to this larger family. [Affine averaging](sumset-relative-flat-counts/Green51RelabelledGraphCounts.lean) · [Relative variance](sumset-relative-flat-counts/Green51SubcriticalFlatPrecision.lean)

Any two surjective presentations of a given carrier differ by a unique automorphism of the output space. The number of onto maps therefore gives the exact finite correction factor. As \(d\) grows, the proportion of binary maps onto a fixed quotient tends to one. The proof applies the finite variance estimate to bounded relative-error events on the cardinality slices. A first-moment bound controls the opposite tail of \(K\), and the central transition strip has vanishing probability. [Quotient count](sumset-relative-flat-counts/Green51FlatFamilyConstants.lean) · [Transfer at the two cutoffs](sumset-relative-flat-counts/Green51FlatPrecisionRegions.lean)

Kim, Lund, Pham and Yoo study incidences and blocking thresholds for random subsets in finite vector spaces. Bishnoi, D'haeseleer, Gijswijt and Potukuchi develop the connection between blocking sets and codes. Here the missing points come from the same Bernoulli sumset whose flat multiplicity is measured. The pinned Green 51 and Green 53 extremal conjectures remain open. [Kim et al.](https://arxiv.org/abs/2203.12801) · [Bishnoi et al.](https://doi.org/10.1112/jlms.12938)

Independent qualification checked 432 notebook source hashes and 435 kernel objects. There were 409 prior dependency-closed receipts and 26 fresh checks, including both pinned host modules and the literal comparison. The 23 new modules matched independently compiled objects byte for byte. All 67 new declarations and 1457 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" namespace Green51AffineCountConcentration
open Finset Filter Real Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green51GaussianPlaneWindow
open scoped Classical Topology

theorem original {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) {x : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x)) :
    ∀ ε>0,Tendsto (fun n => jointFailure n r (p n) ε/present n r (p n)) atTop (𝓝 0) :=
  fun _ ep => conditional_relative hr p ep center

theorem two_atoms {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) {x : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x)) :
    (∀ ε>0,Tendsto (fun n => markFailure n r (p n) (limitingScale r) ε) atTop (𝓝 0)) ∧
    (∀ t : ℝ,t≠0 → t≠log (limitingScale r) →
      Tendsto (fun n => prob (p n) (univ : Finset (Cube (n+2))) (fun A => t< residual n r A)) atTop
        (𝓝 (atomTail (normalCDF (-x)) (log (limitingScale r)) t))) :=
  ⟨fun _ ep => fixed_mark hr p ep center,fun _ nz away => residual_tail hr p nz away center⟩

theorem hyperplanes (p : ℕ → Set.Icc (0:ℝ) 1) {t : ℝ} (tp : 0< t) (small : t< log 4)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget 1 n)/sqrt (flatTarget 1 n)) atTop (𝓝 0)) :
    Tendsto (fun n => prob (p n) (univ : Finset (Cube (n+2))) (fun A => t< residual n 1 A)) atTop (𝓝 (1/2)) := by
  have away : t≠log (limitingScale 1) := by rw [limiting_scale_one];exact small.ne
  have h := residual_tail (r:=1) (by decide) p tp.ne' away center
  simpa only [atomTail,limiting_scale_one,if_pos small,if_neg (not_lt.mpr tp.le),one_mul,zero_mul,add_zero,
    neg_zero,normal_midpoint] using h

theorem calibrated {r : ℕ} (hr : 0< r) (x : ℝ) :
    ∃ p : ℕ → Set.Icc (0:ℝ) 1,
      Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x) ∧
      ∀ ε>0,Tendsto (fun n => jointFailure n r (p n) ε/present n r (p n)) atTop (𝓝 0) := by
  obtain ⟨p,eqn⟩ := schedule_exists hr x
  have center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eqn] with n hn
    rw [hn,add_sub_cancel_left,mul_div_cancel_right₀ _ (sqrt_pos.mpr (target_pos hr n)).ne']
  exact ⟨p,center,original hr p center⟩

end Green51AffineCountConcentration
~~~
