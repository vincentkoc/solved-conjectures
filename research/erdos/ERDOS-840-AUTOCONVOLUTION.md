# Erdős 840 · an upper bound from autoconvolution

Every constant $c$ satisfying the pinned predicate `Erdos840.IsQuasiSidonConstant c` obeys
$$
 c\le\sqrt{40/13}=1.7541160386\ldots .
$$
The notebook proves a transfer inequality. The numerical conclusion composes it with the external, independently replayed bound $C_{1a}\ge13/10$ from Open Math Agents. The complete Lean declaration with no extra hypothesis is `Erdos840Green35.certified_upper` in the joint replay below. This improves the $1.863949\ldots$ upper bound recorded in the pinned Pikhurko variant. The exact supremum in Erdős 840 remains open. [Pinned Erdős 840](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/840.lean) · [Transfer and strict comparison](Erdos840AutoconvolutionTransfer.lean) · [External $13/10$ certificate by akhtyamovpavel](https://github.com/lefttosolve2/open-math-agents/pull/7260) · [Pikhurko, Theorem 3](https://pikhurko.github.io/E/Pikhurko06dm.pdf#page=3)

Tomar reports the stronger continuous bound $C_1\ge1.337$ and applies it to sets with bounded representation counts. The joint replay here uses the two certificates named below in the pinned toolchain. [Tomar, theorem and certificate details](https://www.mefyi.com/papers/first-autocorrelation-constant/)

## The finite inequality

Take a nonempty $A\subseteq\{1,\ldots,N\}$. Write $k=|A|$ and $D=\binom{k+1}{2}-|A+A|$. Here an equal-summand pair counts once. Write $c_\infty$ for Green's infimum on the unit interval, with the essential supremum of the self-convolution. Let $C_{1a}$ be Tao's optimization constant with input interval $[-1/4,1/4]$ and pointwise supremum over $[-1/2,1/2]$. For every positive integer width $h$,
$$
 c_\infty k^2\le 2(N+h)(1+D/h),\qquad C_{1a} k^2\le 4(N+h)(1+D/h).
$$
Taking $h=\lfloor\sqrt{ND}\rfloor+1$ bounds the common factor by $(\sqrt N+\sqrt D)^2+1$, also when $D=0$. Both estimates apply to the source definitions themselves. Green's infimum is proved finite before using its real value. [Finite unit-interval transfer](Erdos840AutoconvolutionFinite.lean) · [Finite half-length transfer](Erdos840AutoconvolutionHalf.lean) · [Rounding estimate](Erdos840AutoconvolutionWidth.lean) · [Pinned Green 35](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/35.lean) · [Pinned constant 1a](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/OptimizationConstants/1a.lean)

For any finite set of integer targets $T$, at most $|T|+D$ unordered pairs land in $T$. Each gives at most two ordered pairs. In particular any half-open window of real length $h$ contains at most $2(h+D)$ ordered sums. This counts all the multiplicity even when one target has a large representation count. [Ordered-pair and real-window estimates](Erdos840AutoconvolutionStrips.lean)

Put $L=N+h$, $w=h/L$, and place a box of height one on $[a/L,a/L+w)$ for each $a\in A$. Their sum has integral $kw$. For a pair $(a,b)$, translating the convolution variable by $a/L$ moves the first box to $[0,w)$ and the second to the sum coordinate $(a+b)/L$. At every integration point in the first box the second indicators count ordered sums in one half-open window. Integrating the preceding bound gives a raw convolution peak of at most $2w(h+D)$. Dividing by $(kw)^2$ gives the unit-interval estimate. Taking $L=2(N+h)$ and translating by $-1/4$ gives the half-length estimate using an explicit square-integrable test function and its defining interval integral. The box method for bounded-representation Sidon problems has classical precedents. Here the hypothesis measures total unordered repetitions and allows unbounded peak multiplicity. [Box integration](Erdos840AutoconvolutionBoxes.lean) · [Martin and O’Bryant](https://arxiv.org/abs/0807.5121) · [Cloninger and Steinerberger](https://arxiv.org/abs/1403.7988)

## Limiting statements

Along arbitrary growing orders with $k^2/N\to c^2$, $c>0$, and $D/N\to d$, the finite inequalities give
$$
 c_\infty c^2\le2(1+\sqrt d)^2,\qquad C_{1a}c^2\le4(1+\sqrt d)^2 .
$$
For the Erdős 840 predicate, the original size and sumset equivalences at **all natural interval lengths** give $D/N\to0$. The source uses $\binom{k}{2}$ in the asymptotic sumset equivalence. The difference of $k$ from the finite pair convention is $o(N)$. Thus each positive attained $c$ satisfies $c_\infty c^2\le2$ and $C_{1a}c^2\le4$. A second independent checked certificate, $c_\infty\ge0.643$, gives $c\le\sqrt{2000/643}=1.763638\ldots$ in the unit-interval normalization. [Limit and predicate](Erdos840AutoconvolutionTransfer.lean) · [Unit-interval certificate by JaviSoto, with Fourier work credited to Dugongue](https://github.com/lefttosolve2/open-math-agents/pull/3533) · [Erdős problem page](https://www.erdosproblems.com/latex/840)

The numerical tests enumerated every nonempty subset up to interval length 10, covering 2,036 sets and 22,451 width choices. They computed the peak of the exact piecewise-linear raw convolution at its integer knots and checked the finite upper bound, the half-length certificate and the rounded-width inequality. The proofs hold for all lengths. Live DeepMind, Left to Solve and Open Math Agents searches turned up the existing Pikhurko and continuous bounds. The result here is their finite-deficit transfer and its consequence for the literal quasi-Sidon predicate. Codex assisted with the formalization. [DeepMind tracking issue](https://github.com/google-deepmind/formal-conjectures/issues/972) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/7464) · [Left to Solve](https://lefttosolve.com/api/solved) · [Cross-problem search](https://github.com/lefttosolve2/open-math-agents/issues?q=%22quasi-Sidon%22+%22autoconvolution%22)

## Joint kernel replay

Run the following from this notebook repository with the pinned Lean 4.33.1 environment active. Set the shell variables `FC` and `OMA` to the Formal Conjectures checkout and an Open Math Agents checkout containing the two named commits. The default notebook replay checks the six transfer modules and their 23 public declarations. This additional replay reads the two immutable external sources, appends one axiom audit to each, and checks the two unconditional numerical declarations in separate modules.

```sh
set -eu
stage=$(mktemp -d)
mkdir -p "$stage/scripts" "$stage/research/erdos" "$stage/research/certificates"
cp scripts/replay-research "$stage/scripts/"
cp research/erdos/Erdos840Autoconvolution*.lean "$stage/research/erdos/"
cert="$stage/research/certificates"
git -C "$OMA" show 8213c746fbf208233da35ae66e643dc06034c173:proofs/Constant1a.mem_Ioc_c1a.lean > "$cert/OmaC1aLower.lean"
git -C "$OMA" show f7ab13bf4c78b26c555c084dc845a89c9dacd6e2:proofs/Green35.variants.c_inf_lower.lean > "$cert/OmaGreen35Lower.lean"
test "$(git hash-object "$cert/OmaC1aLower.lean")" = b446f44d39527fe9821f2a51c268b8c8e4202c5f
test "$(git hash-object "$cert/OmaGreen35Lower.lean")" = d5f5cce4e1013995a4ce4d29da85117c43dcca95
printf '\n#print axioms C1aLower.C1a_ge_13_div_10\n' >> "$cert/OmaC1aLower.lean"
printf '\n#print axioms OMA.Green35Sharp.c_inf_lower_643\n' >> "$cert/OmaGreen35Lower.lean"
cat > "$cert/Erdos840CertifiedC1a.lean" <<'LEAN'
import Erdos840AutoconvolutionTransfer
import OmaC1aLower

/-! The Erdős 840 upper bound with the independently supplied 13/10 certificate. -/
theorem Erdos840Green35.certified_upper {c : ℝ} (h : Erdos840.IsQuasiSidonConstant c) :
    c ≤ Real.sqrt (40/13) :=
  Erdos840Green35.upper_of_thirteen_tenths C1aLower.C1a_ge_13_div_10 h
#print axioms Erdos840Green35.certified_upper
LEAN
cat > "$cert/Erdos840CertifiedGreen35.lean" <<'LEAN'
import Erdos840AutoconvolutionTransfer
import OmaGreen35Lower

/-! The independent unit-interval certificate gives a second numerical comparison. -/
theorem Erdos840Green35.certified_unit_upper {c : ℝ} (h : Erdos840.IsQuasiSidonConstant c) :
    c ≤ Real.sqrt (2000/643) :=
  Erdos840Green35.upper_of_643 OMA.Green35Sharp.c_inf_lower_643 h
#print axioms Erdos840Green35.certified_unit_upper
LEAN
(cd "$FC" && lake env python3 "$stage/scripts/replay-research" Erdos840CertifiedC1a Erdos840CertifiedGreen35)
```
