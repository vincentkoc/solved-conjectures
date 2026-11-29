# Prime patterns on conjugate Cunningham orbits

For either choice of sign, there are odd positive integers $x$ with arbitrarily many primes among $2^j x\pm1$ at positive exponents, while $2^i x\mp1$ is composite at **every** $i\ge0$. The centers vary with the number of primes requested. The two sequences are the canonical Cunningham recurrences started at the neighboring seeds $x-1$ and $x+1$. [Exact pattern theorem](CunninghamAsymmetricPrimePatterns.lean.in) · [Pinned recurrences](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

Fix $m$. The theorem supplies $k\ge2$ depending only on $m$. Choose any $D$ and any set $A$ of at least $k$ indices in $[1,D]$ with residues modulo 36 in
$$\{0,2,4,8,10,12,14,16,18,20,22,26,28,30,32,34\}.$$
There is one $U\subseteq A$ with $|U|>m$ and a constant $\gamma>0$. For arbitrarily large $X$, at least $\gamma X/(1+\log(3X))^E$ odd centers in $(X,2X]$ have their signed prime positions through $D+H_k(X)$ **exactly** at $U$. Every term of the opposite sign is composite. Here $E=2(k+1)+4k+2^{4k}$. With $W_0=140100870$ and $N=\lfloor X/W_0\rfloor$, the extra depth is
$$H_k(X)=\left\lfloor\frac{\pi(\lfloor\log\log\log N\rfloor)}{2(k+2)}\right\rfloor,$$
which tends to infinity. The result allows gaps between the prime sites and leaves the exact-length conjectures open. [Growing count before selecting the recurring pattern](CunninghamCoveredOrbitLowerCount.lean.in) · [Finite-window counts](QuantitativeOrbitReturns.md)

## Why one sign stays composite

Put $P=3\cdot5\cdot7\cdot13\cdot19\cdot37\cdot73$. Use odd centers congruent to $78557\bmod P$ for the prime-rich minus sign and to $-78557\bmod P$ for the prime-rich plus sign. Since $2^{36}\equiv1\bmod P$, a table of 36 exponents certifies compositeness on the other sign at all depths once $x>P+1$. On the surviving sign the 16 displayed classes describe coprimality to $P$ exactly. Selfridge's classical Sierpiński cover and earlier formal verification treat the fixed covered sequence. The prime-rich count uses a varying center in the covering class. [Cover and reflected table](CunninghamConjugateCover.lean) · [Banks et al.](https://math.dartmouth.edu/~carlp/BFLPST_AMS121001.pdf) · [Cowles and Gamboa, ACL2 verification](https://cgi.cse.unsw.edu.au/~eptcs/paper.cgi?ACL22011.2.pdf=)

Parameterize the center by $W_0n+B$ with $B=78557$ or $140022313$. The affine forms at the selected positive sites are admissible and pairwise nonproportional. At a given dyadic scale choose a separate presieve prime for each unwanted site through $D+H$. A prime dividing the unwanted slope or a resultant with a chosen form is excluded. The number of such prime factors is bounded by the binary length of the resultant. The available primes of the Maynard presieve suffice with the stated $H_k(X)$. The affine lower bound holds uniformly for every residue that avoids all chosen forms, so the residue can depend on the window. [Resultants](CunninghamAffineMaskResultants.lean) · [CRT](CunninghamAffineParameterMask.lean) · [Depth estimate](CunninghamCoveredOrbitBudget.lean) · [Uniform residue count](CunninghamUnequalSlopeCounts.lean.in)

## Verification

Lean 4.33.1 rebuilt 58 proof modules and a named-audit module. All 59 passed independent kernel replay. The 128 axiom reports covered all 25 audited declarations and used only `propext`, `Classical.choice` and `Quot.sound`. All 282 compiler-resolved Formal Conjectures sources matched `f606af160664c5a10952e9a957b100a1cd45bbeb` with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The external source manifests matched the previously replayed 190 PrimeGapsLib and 916 Bombieri–Vinogradov modules.

The live and pinned Cunningham source had identical Git blob `8382591fd9ff1deabdb3cede17fc00dfcb2e73e3`. The three Cunningham entries among 24,833 LTS records concern reductions of the two canonical infinitude conjectures. The DeepMind, Open Math Agents, PrimeGapsLib and notebook searches found no matching conjugate-orbit theorem. The notebook’s [growing seed isolation](https://github.com/vincentkoc/solved-conjectures/pull/653) treats one sign at consecutive seeds. The [factor-count result](https://github.com/vincentkoc/solved-conjectures/pull/684) counts prime divisors on the orbit. [DeepMind tracking issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [LTS records](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

An independent integer calculation checked 62,976 terms against the permanent cover. At 1,536 odd centers it tested sites 2, 8 and 14, finding 785 prime values and 122 centers with at least two. Six CRT constructions verified all 480 forced rows at prime cutoffs 1,000, 5,000 and 10,000.

Use the two external packages and pinned Lake environment documented for the unequal-slope count. [Pins and replay environment](UnequalSlopePrimeReturns.md)

```sh
runner="$PWD/research/arxiv/1104.1579/replay-maynard-isolated-gap"
(cd "$FC" && lake env python3 "$runner" --asymmetric)
```

Codex assisted with the formalization.
