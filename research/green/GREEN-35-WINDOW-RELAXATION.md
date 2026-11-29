# Green 35 · finite windows determine the autoconvolution constant

Let $V_n$ be the finite lower bound for the first autocorrelation constant obtained from $n$ equal bins. For **every** $n\ge1$, the pinned half-length constant satisfies
$$
 V_n\ \le\ C_{1a}\ \le\ (1+n^{-1/2})^2 V_n.
$$
In particular $V_n\to C_{1a}$. The same argument on $[0,1]$ gives $V_n/2\to c_\infty$ and proves $C_{1a}=2c_\infty$ for the two upstream Lean definitions. The exact numerical value remains open. [Finite comparison, limits and normalization](Green35WindowLimit.lean) · [Pinned Green 35](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/35.lean) · [Pinned optimization constant 1a](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/OptimizationConstants/1a.lean)

## Which finite problem

For a probability vector $p=(p_0,\dots,p_{n-1})$, let
$$
 F_n(p)=\max_{0\le a\le b\le 2n-2}
  \frac{2n}{b-a+2}\sum_{a\le i+j\le b}p_i p_j,\qquad
 V_n=\inf_p F_n(p).
$$
Pairs are ordered and the denominator includes both endpoint bins. There are $n(2n-1)$ choices of $(a,b)$. Lean uses the unit-interval quantity `Green35Window.value n` equal to $V_n/2$. It takes the infimum over upper bounds feasible for some vector. The clipping lemma proves that testing all translates of all integer windows gives exactly the finite endpoint test above. A minimum exists in the displayed formula by compactness of the simplex and continuity of the finite maximum. The formal comparison uses the infimum directly. [Window objective](Green35WindowProfile.lean) · [Finite endpoint equivalence](Green35WindowEndpoints.lean) · [Feasibility and infimum](Green35WindowValue.lean)

The lower inequality is the bin-mass argument of Cloninger and Steinerberger. On the unit interval the terms with $a\le i+j\le b$ have their convolutions supported in an interval of length $(b-a+2)/n$. Their total integral is the indicated sum of products. Dividing by the interval length bounds the window score by the essential supremum of the full convolution. The half-length version in Tomar’s Lemma 2.1 is the precise $V_n$ above. [Cloninger–Steinerberger, Section 3](https://arxiv.org/pdf/1403.7988) · [Tomar, Section 2](https://hexagonmath.org/pdf/2611.00395v1) · [Integrated strip inequality](Green35WindowMass.lean) · [Partition of an integrable density](Green35WindowPartition.lean)

## The reverse estimate

Choose any vector $p$ and any integer $h\ge1$. On $[0,1]$, place a box of width $h/(n-1+h)$ at each site $i/(n-1+h)$, giving it mass $p_i$. To estimate its self-convolution, translate the first integration variable by the first site. Inside the first box the second factor sees an interval containing at most $h$ consecutive integer sum labels. The total ordered mass in that window is at most $(h+1)F_n(p)/(2n)$. Integrating gives the constructive bound
$$
 2\|f*f\|_\infty\ \le\
 \frac{(n-1+h)(h+1)}{nh}\, F_n(p).
$$
The bound holds pointwise, including at bin boundaries. At $h=\lceil\sqrt n\rceil$, both factors $(n-1+h)/n$ and $(h+1)/h$ are at most $1+1/\sqrt n$. Taking the infimum gives the displayed finite error estimate. [Weighted box identity and integer strip](Green35WindowProfile.lean) · [Test functions in both normalizations](Green35WindowRealization.lean)

Green’s source allows every nonnegative integrable unit-interval density and takes the essential supremum. Tao’s source tests all nonnegative square-integrable functions on the line, measures their mass on $[-1/4,1/4]$ and takes the pointwise supremum over $[-1/2,1/2]$. For this direction, restriction to the input interval gives an integrable test; nonnegativity bounds its convolution by the original convolution on the output interval. Outside that interval both truncated factors cannot contribute together. The proof treats zero input mass separately. [Pointwise lower bound for the full class](Green35WindowHalfLower.lean) · [Correction of the upstream interval and test class](https://github.com/google-deepmind/formal-conjectures/pull/5749)

Schinzel and Schmidt proved convergence for the related coefficient maximum of a squared polynomial. Cloninger and Steinerberger introduced the window relaxation and discussed how closely its lower bounds might approach the optimum. Tomar used the $39$-bin problem to prove $C_1\ge1.337$. Here the finite relative error applies to the window objective itself. It gives an effective approximation once its finite optimization is solved. It supplies no running-time bound for that optimization. [Schinzel–Schmidt, Theorem 1](https://www.impan.pl/shop/publication/transaction/download/product/82617) · [Cloninger–Steinerberger](https://arxiv.org/abs/1403.7988) · [Tomar’s paper and certificate](https://www.mefyi.com/papers/first-autocorrelation-constant/)

## Verification

From the pinned Lean 4.33.1 Lake environment, the notebook command below checks the eight new modules and their existing box dependency. Set `FC` to the Formal Conjectures checkout and start in the notebook. The source blobs for Green 35 and constant 1a match the pinned revision above. Independent exact-rational tests checked the constructed profiles and widths in 27,840 cases using vectors in $\{0,1,2\}^n$ through $n=7$, excluding the zero vector. The checks compare the peak at every knot of the smoothed histogram with the maximum over all finite windows.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" Green35WindowLimit)
```

For a numerical application, the joint replay below gives `Green35Window.certified_lower` proving $c_\infty\ge13/20=0.65$ from akhtyamovpavel’s pinned $C_{1a}\ge13/10$ certificate. Tomar reports a stronger continuous lower bound in a separate Lean 4.35.0-rc3 package. DeepMind, Left to Solve and Open Math Agents also list numerical endpoint proofs, including the unit-interval $0.643$ certificate by JaviSoto and Dugongue. The finite comparison and normalization above use only the definitions. Codex assisted with the formalization. [External $13/10$ proof](https://github.com/lefttosolve2/open-math-agents/pull/7260) · [Unit-interval $0.643$ proof](https://github.com/lefttosolve2/open-math-agents/pull/3533) · [Left to Solve](https://lefttosolve.com/api/solved)

Set `OMA` to an Open Math Agents checkout containing the named commit. The joint replay adds the independent certificate and its application to the notebook closure. Both numerical declarations are audited.

```sh
set -eu
stage=$(mktemp -d)
mkdir -p "$stage/scripts" "$stage/research/green" "$stage/research/erdos" "$stage/research/certificates"
cp scripts/replay-research "$stage/scripts/"
cp research/green/Green35Window*.lean "$stage/research/green/"
cp research/erdos/Erdos840AutoconvolutionBoxes.lean "$stage/research/erdos/"
cert="$stage/research/certificates"
git -C "$OMA" show 8213c746fbf208233da35ae66e643dc06034c173:proofs/Constant1a.mem_Ioc_c1a.lean > "$cert/OmaC1aLower.lean"
test "$(git hash-object "$cert/OmaC1aLower.lean")" = b446f44d39527fe9821f2a51c268b8c8e4202c5f
printf '\n#print axioms C1aLower.C1a_ge_13_div_10\n' >> "$cert/OmaC1aLower.lean"
cat > "$cert/Green35WindowCertifiedLower.lean" <<'LEAN'
import Green35WindowLimit
import OmaC1aLower

/-! The independently certified lower bound in Green’s unit-interval normalization. -/
open scoped ENNReal

theorem Green35Window.certified_lower : ENNReal.ofReal (13/20 : ℝ) ≤ Green35.c ⊤ := by
  rw [Green35Window.green_eq_half]
  apply ENNReal.ofReal_le_ofReal
  linarith [C1aLower.C1a_ge_13_div_10]
#print axioms Green35Window.certified_lower
LEAN
(cd "$FC" && lake env python3 "$stage/scripts/replay-research" Green35WindowCertifiedLower)
```
