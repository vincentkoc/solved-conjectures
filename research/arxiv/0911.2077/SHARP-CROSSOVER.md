# The last permissible bias for the central Slud inequality

For each integer $k\ge1$, there is exactly one $p_k\in(1/2,1)$ at which the inclusive binomial tail $\Pr(\operatorname{Bin}(2k,p)\ge k)$ equals the uncorrected Gaussian tail
$$
1-\Phi\!\left(\frac{(1/2-p)\sqrt{2k}}{\sqrt{p(1-p)}}\right).
$$
On $(1/2,p_k)$ the binomial tail is strictly larger. On $(p_k,1)$ it is strictly smaller. The endpoint satisfies
$$
\lim_{k\to\infty} k(p_k-1/2)^3=\tfrac14 .
$$
Telgarsky described the shrinking upper-half bias window empirically and proved a sufficient cube-root window. This theorem determines the maximal permissible bias by a single crossing for every positive even sample size and gives its leading asymptotic constant. [Original discussion in §6](https://arxiv.org/pdf/0911.2077#page=11) · [Single crossing and limit](TelgarskyLastBias.lean)

## Bounds on each side

For every $A<1/4$, all sufficiently large $k$ and all upper biases with $k(p-1/2)^3\le A$ satisfy the strict lower bound. The earlier upper-half estimate proves strict failure uniformly beyond every fixed $A>1/4$. The two uniform bounds squeeze the rescaled endpoint. [Subcritical validity](TelgarskySharpValidity.lean) · [Supercritical failure](https://github.com/vincentkoc/solved-conjectures/pull/1081)

Write $F(p)=\Pr(\operatorname{Bin}(2k,p)<k)$ and let $G(p)$ be the Gaussian CDF at the argument above. For fixed subcritical $A>0$, the derivative comparison on a slightly wider cube-root interval gives a margin between the magnitudes of the two slopes. The binomial prefix at the wider endpoint is exponentially smaller than the Gaussian CDF at the bias with $k(p-1/2)^3=A$. Integrating the slope comparison gives the desired strict sign. At finite $k$, the shape of the logarithmic slope ratio, strict signs at the center and near one, and the mean value theorem give exactly one zero of $F-G$. [Endpoint estimates](TelgarskyCubicEndpoints.lean) · [Slope comparison](TelgarskyUniformCubicSlopes.lean) · [Unique crossing](TelgarskySingleCrossing.lean)

The pinned DeepMind declaration formalizes Telgarsky’s numbered Conjecture 6.3 for $0<p<1/2$ and adds half the central atom on the Gaussian side. Logical Intelligence proved that declaration. The comparison below checks its type by reflexivity, then checks the upper-half assertions with the original Gaussian CDF, standardization, binomial probability measure and inclusive central event. Zubkov and Serov obtain related binomial estimates with a different Gaussian argument based on relative entropy. [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/0911.2077/Conjecture6_3.lean) · [Logical Intelligence proof](https://github.com/logical-intelligence/proofs/blob/0dbb9215f472c532ca8af1376ed58a7ebca6dec2/LI/Conj63.lean#L8845) · [Zubkov and Serov](https://arxiv.org/abs/1207.3838)

## Kernel replay

Independent elaboration and kernel replay checked 23 modules and reproduced 25 object parts. All 45 embedded reports, 75 inventoried declarations (including four private declarations), and six comparison reports used only the standard axioms. The proof reuses five signed modules from the earlier upper-half estimate. [Earlier notebook proof](UPPER-HALF-WINDOW.md)

```lean
import TelgarskyLastBias

/-! Compare the uncorrected upper-half tails and their sharp boundary with the pinned
lower-half statement, its central-atom term, and its original Gaussian standardization. -/

set_option pp.fullNames true

open NNReal ProbabilityTheory Filter Topology
open Arxiv.«0911.2077».UpperHalf

#check Arxiv.«0911.2077».arxiv.id0911_2077.conjecture6_3

example :
    (type_of% Arxiv.«0911.2077».arxiv.id0911_2077.conjecture6_3) =
      (∀ (p : ℝ) (hp : p ∈ Set.Ioo 0 (1 / 2 : ℝ)) (k : ℕ), 0 < k →
        ∀ σ : ℝ, σ = Real.sqrt (p * (1 - p)) →
          1 - cdf (gaussianReal 0 1) ((1 / 2 - p) * (NNReal.sqrt (2 * k : ℝ≥0) : ℝ) / σ) +
            1 / 2 * ((2 * k).choose k : ℝ) * σ ^ (2 * k) ≤
            (binomial (2 * k) ⟨p, hp.1.le, hp.2.le.trans (by norm_num)⟩).real
              (Set.Icc k (2 * k))) := rfl

example (k : ℕ) (hk : 0 < k) (p : unitInterval) (hp : 1/2 < (p : ℝ)) (hu : (p : ℝ) < 1) :
    let B := (binomial (2*k) p).real (Set.Icc k (2*k))
    let G := 1 - cdf (gaussianReal 0 1)
      ((1/2 - (p : ℝ)) * (NNReal.sqrt (2*k : ℝ≥0) : ℝ) / Real.sqrt (p * (1 - (p : ℝ))))
    (G < B ↔ (p : ℝ) < lastBias k) ∧ (G = B ↔ (p : ℝ) = lastBias k) ∧
      (B < G ↔ lastBias k < (p : ℝ)) := by
  have hs : (NNReal.sqrt (2*k : ℝ≥0) : ℝ) = Real.sqrt (2*(k : ℝ)) := by simp
  simpa only [hs,score] using (central_slud_crossover k hk).2 p hp hu

example (A : ℝ) (hA : A < 1/4) :
    ∀ᶠ k : ℕ in atTop, ∀ p : unitInterval, 1/2 < (p : ℝ) →
      (k : ℝ) * ((p : ℝ)-1/2)^3 ≤ A →
        1-cdf (gaussianReal 0 1)
          ((1/2-(p : ℝ))*(NNReal.sqrt (2*k : ℝ≥0) : ℝ)/Real.sqrt (p*(1-(p : ℝ)))) <
        (binomial (2*k) p).real (Set.Icc k (2*k)) := by
  filter_upwards [cube_root_validity hA] with k h p hp hs
  have he : (NNReal.sqrt (2*k : ℝ≥0) : ℝ) = Real.sqrt (2*(k : ℝ)) := by simp
  simpa only [he,score] using h p hp hs

example : Tendsto (fun k : ℕ => (k : ℝ)*(lastBias k-1/2)^3) atTop (𝓝 (1/4)) :=
  last_bias_limit

#print axioms Arxiv.«0911.2077».UpperHalf.cube_root_validity
#print axioms Arxiv.«0911.2077».UpperHalf.central_slud_crossover
#print axioms Arxiv.«0911.2077».UpperHalf.last_bias_crossing
#print axioms Arxiv.«0911.2077».UpperHalf.last_bias_limit
#print axioms Arxiv.«0911.2077».UpperHalf.endpoint_failure_each
#print axioms Arxiv.«0911.2077».UpperHalf.cubic_endpoint_margin
```
