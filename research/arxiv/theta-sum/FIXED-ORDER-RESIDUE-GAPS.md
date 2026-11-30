# Exact loss exponents for fixed-order residue models

Let \(R(p)=S(p)/p-\tfrac12\log p\) at the primes, where \(S\) is the integer floor sum in the pinned source. Fix \(r\ge1\) and a positive integer \(H\). Fit \(R(p)\) by a sum of arbitrary real tables. Each table may read the residues of \(p\) modulo at most \(r\) integers from \(1\) through \(H\). The entries may be chosen after observing all the primes through \(X\). Let \(E_r(H)\) denote the limit, as \(X\) increases, of the smallest attainable sample mean-square error. Let \(E_\infty(H)\) be the corresponding error for a single unrestricted table modulo \(L=\mathrm{lcm}(1,\ldots,H)\). [Fitted-limit theorem](ThetaFixedOrderOptimalFits.lean) · [Full-period prediction](OPTIMAL-PERIOD-CONSTANT.md) · [Canonical source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

The excess error \(\Delta_r(H)=E_r(H)-E_\infty(H)\) is eventually positive. Its exact power exponent is
\[
\lim_{H\to\infty}\frac{\log\Delta_r(H)}{\log H}=-\frac{r+1}{2}.
\]
Every further residue coordinate gives \(\Delta_{r+1}(H)/\Delta_r(H)\to0\). More precisely, write \(x=\lfloor\sqrt H\rfloor\) and let \(\kappa\) be the full-conductor tail coefficient. For each \(C>\kappa\) there is \(c_r>0\) such that eventually
\[
\frac{c_r}{(x\log x)^{r+1}}<\Delta_r(H)<\frac C{x^{r+1}}.
\]
The powers of the logarithm between these bounds remain undetermined. This is a statement about squared error for the original prime residual. Fraser gives an asymptotic formula for the full sum, and Open Math Agents accepted Gaiser’s proof of its eventual lower growth. [Fraser](https://zenodo.org/records/23935368) · [Gaiser](https://github.com/lefttosolve2/open-math-agents/pull/84530). [Exponent](ThetaFixedOrderGapExponent.lean) · [Successive orders](ThetaFixedOrderGapHierarchy.lean) · [Two-sided bounds](ThetaFixedOrderInteractionGap.lean) · [Paper, §3](https://arxiv.org/pdf/2501.03234v3#page=4)

## Proof

A primitive Fourier mode of conductor \(q\mid L\) is visible precisely when \(q\) divides the lcm of at most \(r\) moduli bounded by \(H\). Joint tables on residue tuples are exactly functions periodic at their lcm, including noncoprime and repeated moduli. Fourier inversion constructs a real predictor attaining the projection bound. Uniform control of the sample quadratic form lets each table be refitted at each \(X\). Thus \(\Delta_r\) is the energy of the missing modes with \(q\mid L\). [Residue keys](ThetaFiniteResidueKeys.lean) · [Support](ThetaFixedOrderResidueTables.lean) · [Attaining tables](ThetaFixedOrderProjection.lean)

For the upper bound, start with the prime-power factors of \(q\). Merge two blocks whenever their product is at most \(H\). If \(t\ge2\) blocks survive, every pair product exceeds \(H\), so the square of their total product exceeds \(H^t\). Hence every \(q\mid L\) with \(q^2\le H^{r+1}\) fits in \(r\) coordinates. Summing the full conductor tail beyond \(x^{r+1}\) gives the upper inequality. [Packing lemma](ThetaFixedOrderConductorPacking.lean) · [Tail transfer](ThetaFixedOrderCapturedConductors.lean) · [Tail coefficient](FULL-CONDUCTOR-TAIL-CONSTANT.md)

For the lower bound, choose any \(r+1\) distinct primes in \((x,2x]\). Their product divides \(L\) once \(2x\le H\), yet no modulus at most \(H\) can carry two of them. The resulting conductors are distinct, odd, and each contributes energy at least a universal positive constant times its inverse square. The prime number theorem gives asymptotically \((x/\log x)^{r+1}/(r+1)!\) choices. This gives the lower bound with \(r+1\) logarithmic factors. The earlier pairwise result is the case \(r=2\). [Missing products](ThetaFixedOrderPrimeProducts.lean) · [Binomial count](ThetaFixedBandBinomialCounts.lean) · [Conductor energy](INDIVIDUAL-CONDUCTOR-ENERGY.md) · [Pairwise case](PAIRWISE-RESIDUE-PREDICTION.md)

## Kernel replay

Lean 4.33.1 checked 36 modules in fresh kernel processes, including all new sources, the pinned DeepMind statement, fifteen external PNT modules and both documented bridges. Signed predecessor replay receipts matched source, object and transitive imports for 198 further notebook modules. The closure covers 216 notebook sources and 734 distinct standard-only axiom reports. The canonical source and its 281 transitive FC imports matched the pinned Git blobs. Four upstream objects affected by a later FC change had independent rebuild and kernel receipts at the pin.

## Ordinary-prime specialization

The standalone bridge uses the notebook's pinned Wiener proof of the prime number theorem in progressions. It discharges the analytic input to all five declarations below. [Wiener proof and exact revision](NATURAL-PRIME-MEAN.md) · [Active reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589)

```lean
import ThetaFixedOrderGapExponent
import ThetaPNTCorollaries

/-! Exact population and refitted-sample loss exponents for fixed-order residue models of the original prime theta residual. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaFixedOrderGapSource
open ThetaFixedOrderGapHierarchy (gap)
open ThetaFixedOrderOptimalFits (fitted)
open ThetaFixedOrderFourierLoss (floorRisk)
open ThetaConductorModelMean (coefficient)
open ThetaPNTCorollaries (progression_mangoldt)

theorem fitted_limit (r H : ℕ) : Tendsto (fitted r H) atTop (𝓝 (floorRisk r H)) :=
  ThetaFixedOrderOptimalFits.fitted_limit r H progression_mangoldt

theorem exponent {r : ℕ} (positive : 0<r) :
    Tendsto (fun H : ℕ => log (gap r H)/log (H:ℝ)) atTop (𝓝 (-(↑(r+1:ℕ):ℝ)/2)) :=
  ThetaFixedOrderGapExponent.original progression_mangoldt positive

theorem hierarchy (r : ℕ) : Tendsto (fun H => gap (r+1) H/gap r H) atTop (𝓝 0) :=
  ThetaFixedOrderGapHierarchy.original progression_mangoldt r

theorem lower (r : ℕ) : ∃ c : ℝ,0<c ∧ ∀ᶠ H : ℕ in atTop,c<((H.sqrt:ℝ)*log H.sqrt)^(r+1)*gap r H :=
  ThetaFixedOrderInteractionGap.lower progression_mangoldt r

theorem upper {r : ℕ} (rp : 0<r) {C : ℝ} (hc : coefficient<C) :
    ∀ᶠ H : ℕ in atTop,(H.sqrt:ℝ)^(r+1)*gap r H<C :=
  ThetaFixedOrderInteractionGap.upper progression_mangoldt rp hc

end Arxiv.«2501.03234».ThetaFixedOrderGapSource
#print axioms Arxiv.«2501.03234».ThetaFixedOrderGapSource.fitted_limit
#print axioms Arxiv.«2501.03234».ThetaFixedOrderGapSource.exponent
#print axioms Arxiv.«2501.03234».ThetaFixedOrderGapSource.hierarchy
#print axioms Arxiv.«2501.03234».ThetaFixedOrderGapSource.lower
#print axioms Arxiv.«2501.03234».ThetaFixedOrderGapSource.upper
```
