# Nonzero digits of rational radicals

For every $N\ge6$, at least $\sqrt{2N}-2$ of the first $N$ binary digits after the radix point of $\sqrt2$ are ones. The finite integer inequality is $2\max(N-2,0)\le(1+D)(2+D)$, where $D$ counts those ones. Vandehey proved the asymptotic lower bound with the same leading constant and a larger constant along a subsequence. Bailey, Borwein, Crandall and Pomerance had established the degree-dependent exponent for general algebraic irrationals. [Binary proof](BorelSquareRootBits.lean) · [Vandehey, Theorems 1 and 2](https://arxiv.org/abs/1711.01722) · [Bailey, Borwein, Crandall and Pomerance](https://escholarship.org/uc/item/44t5s388)

## All bases

Fix an integer base $b\ge2$ and a positive irrational algebraic $x$ with $qx^d=a$, where $q,d$ are positive integers and $a$ is a nonnegative integer. Write $s_b(m)$ for the base-$b$ digit sum of $m$, and $D_b(x,N)$ for the count of nonzero digits in the first $N$ fractional places. For each integer $C\ge0$ with $qd x^{d-1}\le b^C$ and every $N\ge0$,
\[
 (b-1)\max(N-C,0)\le
 s_b(q)\big(s_b(\lfloor x\rfloor)+(b-1)D_b(x,N)\big)^d .
\]
In particular the count grows at least on the scale $N^{1/d}$ for each fixed choice of parameters. For nonsquare $a$ and $2\sqrt a\le2^C$, let $w=s_2(\lfloor\sqrt a\rfloor)+D_2(\sqrt a,N)$. The binary square estimate reads $2\max(N-C,0)\le w(w+1)$. [All-base inequality](BorelRadicalNonzeroDigits.lean) · [Binary square estimate](BorelBinarySquareWeight.lean)

The proof compares $q\lfloor b^N x\rfloor^d$ with $a b^{dN}$. The strictly positive difference has a short base-$b$ expansion relative to $dN$, so subtraction forces a long string of digits $b-1$ in the lower part of the former integer. Digit sums are submultiplicative. In binary, each off-diagonal pair in a square contributes twice at the same position and carries to a single higher place. This gives the triangular bound. [Rounding](BorelRadicalRounding.lean) · [Borrowing](BorelRadicalBorrow.lean) · [Prefix digits](BorelRadicalDigitPrefix.lean)

## Scope against the source

The pinned conjecture asks for every fixed block to have its prescribed limiting frequency in every base for every irrational algebraic real. The estimates count single nonzero digits for rational radicals and give no positive limiting frequency or block equidistribution. Borel's conjecture remains open. DeepMind corrected the original digit-block predicate. The existing OMA reductions concern passing between definitions and sufficient conditions for normality. [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/AlgebraicNormality.lean) · [DeepMind digit-block correction](https://github.com/google-deepmind/formal-conjectures/pull/5752) · [Existing reduction](https://github.com/lefttosolve2/open-math-agents/pull/8476)

Independent Lean 4.33.1 elaboration and kernel replay covered the pinned problem and seven notebook modules. All 24 embedded reports and all 28 declarations audited from the compiled environment used at most `propext`, `Classical.choice` and `Quot.sound`.

```lean
import BorelSquareRootBits

/-! Compare the counted fractional digits and source hypotheses. -/

set_option pp.fullNames true

open AlgebraicNormality AlgebraicNormality.RadicalDigits NormalNumber

example : (∀ x : ℝ, IsIrrationalAlgebraic x → ∀ b : ℕ, 2 ≤ b → IsNormalInBase b x) =
    (type_of% @AlgebraicNormality.irrational_algebraic_absolutely_normal) := rfl

example (x : ℝ) : IsIrrationalAlgebraic x = (IsAlgebraic ℚ x ∧ Irrational x) := rfl

example (x : ℝ) (N : ℕ) : oneBits x N = ((Finset.range N).filter fun j =>
    ⌊(2 : ℝ)^(j+1) * Int.fract x⌋₊ % 2 = 1).card := rfl

example (b N : ℕ) (x : ℝ) : nonzeroDigits b x N = ((Finset.range N).filter fun j =>
    ⌊(b : ℝ)^(j+1) * Int.fract x⌋₊ % b ≠ 0).card := rfl

#print axioms AlgebraicNormality.RadicalDigits.original
#print axioms AlgebraicNormality.RadicalDigits.sqrt_two_original
#print axioms AlgebraicNormality.RadicalDigits.sqrt_two_lower
```

From the pinned checkout, with `runner` pointing to the notebook's `scripts/replay-research`, run the following command.

```sh
lake env python3 "$runner" BorelSquareRootBits
```
