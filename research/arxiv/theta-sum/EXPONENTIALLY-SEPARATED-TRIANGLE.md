# A small theta sum forces a negative contribution at widely separated indices

Let \(R_Y(p)\) be the part of the signed cotangent formula for \(S(p)\) from odd \(u,v\) with \(1\le u,v<p\) and \(Yv<u\). For all sufficiently large odd primes, set \(Y=\lfloor\exp(\sqrt{\log p}/32)\rfloor\). Then
\[
  S(p)\le \tfrac1{100}p\log p
  \quad\Longrightarrow\quad R_Y(p)<-\tfrac13p\log p .
\]
This tests the original integer sum, including primes \(p\equiv1\bmod8\). The theorem determines which pairs must carry a negative contribution of logarithmic size. Whether they can do so at arbitrarily large primes is open. [Original sum and pinned growth conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Berndt, Bhat, Meyer, Xie and Zaharescu](https://doi.org/10.1007/s00025-025-02584-2) · [Lean statement](ThetaSeparatedTriangleObstruction.lean)

## Kernel replay

Independent Lean 4.33.1 replay checked 47 modules, including the 46 notebook sources and the pinned DeepMind source. All 176 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Quantitative range

Write \(L_2(p)=1+\log(1+\log p)\). Uniformly for integers \(Y\ge1\) satisfying \(Y\lceil(1+\log p)^2\rceil\le\lfloor p/2\rfloor\), all sufficiently large odd primes satisfy
\[
 \left|S(p)-R_Y(p)-\tfrac12p\log p\right|
 \le p(2+\log Y)\bigl(513L_2(p)+128\log Y\bigr).
\]
Consequently \(S(p)-R_{Y(p)}(p)=(\tfrac12+o(1))p\log p\) for every eventually positive integer scale with \(\log Y(p)=o(\sqrt{\log p})\) along the positive integers. At the boundary \(\log Y\le a\sqrt{\log p}\), any error coefficient \(128a^2+\varepsilon\) is admissible for fixed \(a\ge0,\varepsilon>0\). [Finite error](ThetaContractedTriangleError.lean) · [Scale estimates](ThetaTriangleAspectScale.lean) · [Uniform and subcritical limits](ThetaSeparatedTriangleObstruction.lean)

For \(Y=\lfloor\exp(a\sqrt{\log p})\rfloor\), every \(b<1/2-128a^2\) gives a sufficient condition for the pinned lower-growth conjecture. An eventual lower bound \(R_Y(p)\ge-bp\log p\) on the odd primes implies \(S(p)>np\) there eventually for every fixed natural \(n\). More generally \(S(p)\le cp\log p\) forces \(R_Y(p)<-bp\log p\) for every \(b<1/2-128a^2-c\). [Lean reduction and its quantified obstruction](ThetaSeparatedTriangleObstruction.lean)

## Controlling the discarded rows

For \(u=2j+1\), the retained indices \(v=2k+1\) are exactly \(k<(2j+Y)\mathbin{\mathrm{div}}(2Y)\). The harmonic weight of the band \(u/Y\le v<u\) gives a numerator bound \(p(1+\log Y)\). Above the diagonal, a complete period of the nondivisible sign has sum zero. Together these estimates cost at most \(p(2+\log Y)\) per unweighted row. [Integer cutoff](ThetaContractedOddIndices.lean) · [Harmonic estimate](ThetaContractedTriangleMesh.lean) · [Signed rows](ThetaContractedThetaRows.lean)

Use a frequency threshold \(H=Y\lceil(1+\log p)^2\rceil\). A row admitting a pair of small signed frequencies divides the product of \(ip-j\) and \(ip+j\) over \(1\le i,j\le H\). Its normalized absolute contribution is at most \((2+\log Y)/u\). For every remaining row, partial summation from \(v\ge u/Y\) gives \(8Y(1+\log p)/(Hu)\). Summing the first bound over divisors of the product and the second over all rows gives the uniform estimate. [Row costs](ThetaContractedRowCost.lean) · [Divisor aggregate](ThetaContractedTriangleBound.lean) · [Upper-triangle main term](UPPER-TRIANGLE-MAIN-TERM.md)

The Hardy-row and even-continued-fraction reductions have different remaining hypotheses. This notebook result concerns a geometric restriction of the signed cotangent formula. [Hardy-row issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Continued-fraction reduction](https://github.com/lefttosolve2/open-math-agents/pull/21388) · [Finite-grid prefix estimate](https://github.com/lefttosolve2/open-math-agents/pull/28015)

Codex assisted with the derivation and Lean formalization.
