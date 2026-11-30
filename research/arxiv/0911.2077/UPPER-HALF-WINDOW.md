# The upper-half window for the central Slud bound

For $B\sim\operatorname{Bin}(2k,p)$, $1/2<p<1$, put $d=p-1/2$, $v=p(1-p)$ and $z=-d\sqrt{2k/v}$. The uncorrected central Slud inequality is $1-\Phi(z)\le\Pr(B\ge k)$. For every real $A>1/4$ there is $K_A$ such that, for **every** $k\ge K_A$ and **every** upper-half bias with $kd^3\ge A$,
$$
\Pr(B\ge k)<1-\Phi(z).
$$
Thus the upper endpoint lies within $(A/k)^{1/3}$ of one half. Telgarsky observed the shrinkage empirically and proved that the inequality holds up to $p=1/2+(e^{l(2k)}/(2k))^{1/3}/6$, with $l(2k)\to0$. Together the estimates determine the cube-root order of the even-sample window. Matching the leading constants remains open here. [Uniform Lean theorem](TelgarskyUpperHalfWindow.lean) · [Telgarsky, §6 and Appendix B](https://arxiv.org/pdf/0911.2077#page=11)

The pinned DeepMind declaration formalizes Telgarsky’s numbered Conjecture 6.3 for $p<1/2$, with an additional half of the central atom on the Gaussian side. Logical Intelligence proved that statement. The comparison `source_statement` checks its exact type by reflexivity. The upper-half theorem uses the same real Gaussian CDF, binomial measure and inclusive event with the hypotheses above. Serov and Zubkov give a related uniform two-sided comparison using a Gaussian argument built from binary relative entropy. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/0911.2077/Conjecture6_3.lean) · [Logical Intelligence proof](https://github.com/logical-intelligence/proofs/blob/0dbb9215f472c532ca8af1376ed58a7ebca6dec2/LI/Conj63.lean#L8845) · [Zubkov and Serov](https://arxiv.org/abs/1207.3838)

## A finite failure test

The single atom $B=k-1$ gives $8(2k+1)\Pr(B<k)\ge(4v)^{k+1}$ for $k\ge1$. A Gaussian Chernoff estimate gives $\Phi(z)\le e^{-ka/(1-a)}$, where $a=4d^2$. The difference of exponential rates is
$$ H(a)=\log(1-a)+\frac a{1-a}\ge\frac{a^2}2. $$
It follows that $8(k-1)d^4>1+\log(8(2k+1))$ suffices for strict failure for every $1/2<p<1$. In particular it gives uniform failure on each interval $[1/2+\varepsilon,1)$. [Exponent estimates](TelgarskyEntropyEstimates.lean) · [Finite test](TelgarskyFiniteFailure.lean)

## Why the cube-root scale appears

Write $F(p)=\Pr(B<k)$ and $G(p)=\Phi(z)$. Differentiating the binomial prefix telescopes to $-F'(p)=k\binom{2k}{k}p^{k-1}(1-p)^k$. Differentiating the CDF gives $-G'(p)=\varphi(z)\sqrt{2k}/(4v^{3/2})$, where $\varphi$ is the standard Gaussian density. Wallis’ inequality bounds the squared ratio of these magnitudes below by
$$
\frac{2k}{2k+1}\,\frac{(1-a)^3}{(1+2d)^2}\,e^{2kH(a)}.
$$
For $0<d\le1/4$, this lower bound exceeds one whenever $16kd^3>4+17d$. Hence $F-G$ decreases on a bias interval above the cube-root cutoff. The finite test makes $F-G$ positive at a fixed right endpoint; monotonicity transfers that strict sign to the smaller biases in the interval. The finite test also covers every larger bias. [Derivatives of the actual tails](TelgarskyTailDerivatives.lean) · [Wallis bound and slope comparison](TelgarskyWallisComparison.lean)

## Verification

From the pinned Formal Conjectures Lake environment, with `runner` the path to this notebook’s `scripts/replay-research`, run

```sh
lake env python3 "$runner" TelgarskyUpperHalfWindow
```

The independent replay covers the original DeepMind module and five proof modules. All 20 named reports, including the type comparison and the uniform endpoint theorem, use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
