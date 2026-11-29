# Two sign reversals in the full signed Hardy moments

For an odd prime \(p\), put \(x_h=S'(h,p)/p\) for each even \(h\) with \(1\le h<p\). For \(d\ge0\), define
\[
 M_p(d)=\sum_h x_h|x_h|^d .
\]
Every row contributes. At \(d=0\), the exact value is \(S(p)/p\), with both \(S'\) and \(S\) taken from the pinned DeepMind source. The power of the magnitude in a nonzero summand is \(s=1+d\). [Definition and exact linear endpoint](ThetaHardyMomentZeros.lean) · [Pinned definitions](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

Fix **any** \(0<d\le 1/65536\) and \(0<\varepsilon<1/2\). There is a reduced prime progression inside \(1\bmod8\) on which the primes satisfying all of the following conditions have divergent reciprocal sum.

- \(\lvert S(p)/(p\log p)-1/2\rvert<\varepsilon\), so \(M_p(0)>0\).
- \(M_p(d)<-1/(10368d^2)\), and \(M_p(1)>0\).
- There are \(0<x<d<y<1\) with \(M_p(x)=M_p(y)=0\).

The negative sign at \(d\) and the positive quadratic sign hold eventually throughout this progression. A second reduced progression inside \(1\bmod8\) gives \(M_p(d)>1/(10368d^2)\) eventually. Both use modulus \(8D^2\) for \(D=\prod_{j<H}(2j+1)\) at a sufficiently large fixed \(H=H(d)\), with residues \(2D^2-1\) and \(1\), respectively. [Two zeros on the same primes](ThetaHardyMomentZeros.lean) · [Both prime progressions](ThetaHardyDoublePole.lean) · [Earlier reciprocal-mass theorem](PRIME-PROGRESSIONS.md)

The two sign reversals hold at **every sufficiently large prime** in the first progression when combined with Matt Gaiser's OMA proof of Conjecture 4.4. The notebook proves this implication with the literal upstream theorem type as its sole analytic hypothesis. The OMA source identifies its sum with the pinned definition by reflexivity and supplies \(S(p)\ge p\log p/(4\pi^2)\) eventually, which fixes the sign at \(d=0\). The stronger ratio condition throughout the class follows from Samson Fraser's revised preprint, \(S(p)=\tfrac12p\log p+O(p(\log p)^{19/20})\). The signed-power bounds and the divergent reciprocal sum above have independent notebook proofs. [Whole-class implication](ThetaHardyWholeClassZeros.lean) · [OMA proof and checker report](https://github.com/lefttosolve2/open-math-agents/pull/84530) · [Immutable proof](https://github.com/lefttosolve2/open-math-agents/blob/5d880d1965789481ffda5266a10fe828bd3f8a90/proofs/Arxiv.2501.03234.conjecture_4_4.lean) · [Fraser, revised preprint](https://zenodo.org/records/23935368)

## Kernel replay

Independent Lean 4.33.1 replay checked 48 modules, including the 47 notebook sources and the pinned DeepMind source. All 208 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Size on both sides

For each fixed \(d>0\) and \(\delta>0\), eventually at every odd prime,
\[
 |M_p(d)| < (1+1/d)^2+\delta .
\]
Hence as \(d\downarrow0\), the positive and negative extremes over large primes \(p\equiv1\bmod8\) both have order \(d^{-2}\). For every fixed \(d\ge1\), the lower limit at all odd primes is at least \(7/16\). The large positive row corresponding to the primitive fraction \(1/1\) supplies the quadratic lower bound. All other labels together have square mass at most \(9/16\). the one-variable sum of reciprocal squares over positive odd integers is at most \(5/4\) by telescoping, so the full two-variable mass is at most \(25/16\). [Quadratic and higher signed moments](ThetaQuadraticHardySign.lean) · [Upper bound and opposite progression bounds](ThetaHardyDoublePole.lean)

## Proof

Use the rational labels of the largest Hardy rows at cutoff \(K=\lfloor p^{1/8}\rfloor\). The normalized absolute first moment of all rows is \(O((1+\log p)^2)\). On each omitted row \(\lvert x_h\rvert\le 2/p^{1/8}\), so the total omitted power mass tends to zero for every fixed \(d>0\). On a retained row, \(\lvert x_h-\sigma_p(u,b)/(ub)\rvert\le(K+1)/p\). The signed power \(x\mapsto x|x|^d\) is \((1+d)\)-Lipschitz on \([-1,1]\). Since there are at most \(K^2\) labels, the entire approximation error tends to zero. The absolute convergence of \(\sum_{u,b\ge1}(ub)^{-1-d}\) then replaces \(K\) by a fixed cutoff to any prescribed accuracy, uniformly over sufficiently large odd primes. [Moving cutoff](ThetaHardyMomentCutoff.lean) · [Signed power approximation](ThetaHardyMellinApproximation.lean) · [Uniform fixed cutoff](ThetaHardyPowerTail.lean) · [Earlier classification of the largest rows](SIGNED-EXTREME-HARDY-ROWS.md)

On the positive class the terms indexed by \((u,b)\) and \((b,u)\) have nonnegative combined sign. Take \(L\) with \(1/(6d)\le H_L\le1/(6d)+1\), where \(H_L=\sum_{k=1}^L1/k\). A block of paired labels supplies signed power coefficient at least \(H_L^2/144\). Reflection to the negative class reverses all signs except those with \(b=1\), whose total weight is at most \(1+1/d\) by sum–integral comparison. This leaves the asserted \(d^{-2}\) term with either prescribed sign. The proof of the two zeros then uses continuity in \(d\) at each fixed prime. [Paired coefficients](ThetaPoweredHardyBias.lean) · [Unit-denominator contribution](ThetaHardyPowerAnchors.lean)

## Sources and scope

Liu and Zhang obtain Farey-local estimates and mean values of the ordinary even powers of the same Hardy sum. Even powers discard each row's sign. The moment considered here retains it for every real \(d\ge0\). Lägeler gives a continued-fraction evaluation of the individual sums. The checked DeepMind issue, OMA overshoot reduction and Left to Solve entries supplied no matching signed-power or two-zero theorem. The signed moments use the entire family of nonzero canonical rows. Conjecture 1.1 also includes the small odd primes omitted by an eventual estimate. [Liu and Zhang (2004)](https://www.i-repository.net/contents/osakacu/sugaku/111F0000002-04104-1.pdf#page=4) · [Lägeler, *Continued fractions and Hardy sums*](https://link.springer.com/article/10.1007/s12188-024-00283-3) · [Original paper](https://arxiv.org/pdf/2501.03234v3#page=4) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [OMA H3](https://github.com/lefttosolve2/open-math-agents/pull/21388)

Codex assisted with the derivation and Lean formalization. [Replay instructions](../../README.md)
