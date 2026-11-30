# The shape of a useful fixed covering template

Let \(p\) be prime, \(k=\lfloor\sqrt p\rfloor\), and let \(A\) be a uniform \(k\)-subset of the cyclic group. Fix \(c\in\mathbb R\) and \(\rho>0\). A prescribed template \(T\) qualifies when \(|T|\le k(\log k+c)\) and \(\Pr(A+T=\mathbb Z/p)\ge\rho\). Write \(I_l(d)=\{0,d,\dots,(l-1)d\}\) and \(\delta_T(v)=|(v+T)\setminus T|\).

There are constants \(D,R,C\) depending only on \(c,\rho\). For every sufficiently large \(k\), each qualifying \(T\) admits a nonzero direction \(d\) such that

* all shifts \(v\) with \(\delta_T(v)<Dk\) lie in a translate of \(I_l(d)\) for some \(l\le Ck\);
* a union of at most \(R\) cyclic intervals in direction \(d\) differs from \(T\) in at most \(Ck\) sites.

Both conclusions hold for the same direction. A fixed positive confidence supplies at least \((\rho e^{-c}/4)k\) such shifts after choosing \(D\). The size and confidence assumptions refer to a template selected before sampling. Green 39 asks about the existence of an adaptive complement of size at most \(100k\). [Pinned Green 39](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean) · [Effective periods and template entropy](https://github.com/vincentkoc/solved-conjectures/pull/941).

## From shifts to intervals

Let \(H=\{v:\delta_T(v)<Dk\}\), start with \(B_0=H\), and form \(B_{j+1}=B_j+B_j\). The triangle inequality and the prime overlap bound give \(|B_j|\le4\cdot 2^jDk\) as long as the loss scale fits inside \(T\). Every fixed number of steps fits for large \(k\) because templates of size \(O(k)\) have vanishing success probability. If every step grew by a factor greater than 2.04, the normalized counts \(|B_j|/2^j\) would eventually exceed that uniform bound. Some bounded index therefore satisfies \(25|2B_j|\le51|B_j|\).

At prime order the sparse cyclic Deshouillers–Freiman inverse theorem places this \(B_j\) in a progression of length at most \(|2B_j|-|B_j|+1\). The one-coset and three-coset alternatives contain at most three points. The progression is dense enough that \(B_j\) meets its translate by each of \(0,d,\ldots,4nd\), where \(n=\lfloor|B_j|/20\rfloor\). Each of these steps is a difference of two shifts with small loss. [Schoen, Theorem 2](https://www2.math.ethz.ch/EMIS/journals/INTEGERS/papers/d17/d17.pdf) · [aliuyar1234's Lean proof of the sparse cyclic input](https://github.com/lefttosolve2/open-math-agents/pull/74359).

For a finite cyclic set with \(\delta_T(id)\le E\) for every \(0\le i\le4n\), count occupied sites in each sliding window of length \(4n\). Summing the number of ends of all integer superlevel sets gives exactly \(\delta_T(4nd)\). Some central threshold gives a set \(S\) satisfying
\[
 2n\,|\{x\in S:x+d\notin S\}|\le E,
 \qquad |T\triangle S|\le8E.
\]
The error bound sums disagreements between a site and each of the shifted sites in its window. Here \(n\) is bounded below by a positive multiple of \(k\) and \(E=O(k)\). For example, with \(K\ge4e^c/\rho\) integral, the proof takes \(N=201DK\), permits at most \(40K2^ND+1\) intervals, and bounds the edits by \(16\cdot 2^NDk\). Conversely, editing \(e\) sites in a set with \(r\) ends gives \(\delta_T(id)\le e+ir\). This last inequality bounds translation loss.

## How many edits are necessary?

Take exact cardinality \(\lfloor k(\log k+c)\rfloor\) and \(0<\rho<1\). Suppose \(R(k)/k\to0\) and \(E(k)/k\to\beta\) with \(0\le\beta<c+\log(1-\rho)\). Among all useful templates, the fraction within \(E(k)\) edits of a set with at most \(R(k)\) ends in some nonzero direction is at most \(\exp(-\eta k\log k)\) for some \(\eta>0\) and all sufficiently large \(k\). Thus allowing a sublinear number of runs still leaves a linear edit budget necessary for most useful templates in this range.

To see the exponent, encode the direction, the membership at zero, the boundary sites of the run set, and the edited sites. The logarithm of the number of such approximations is at most \((\beta+o(1))k\log k\). The earlier interval-extension construction gives a larger exponent for the number of useful templates. [Prime-window catalogue lower bound](https://github.com/vincentkoc/solved-conjectures/pull/941).

## Verification

Lean 4.33.1 independently compiled and kernel-replayed 14 new notebook modules with 29 named axiom reports. A further 107 modules and 189 reports qualified from complete prior receipts. The identical generated comparison passed against the development objects and against the independent build. It checked 30 named reports, the original OMA theorem type, and the canonical Green 39 predicate at its pinned prime, sample size, and budget. The input audit verified 282 pinned sources and 1,405 object components. All reported axioms were among `propext`, `Classical.choice` and `Quot.sound`.

The sparse inverse input follows OMA revision `f06fa144209c889d13066d291d96e44f7160da9c`. The notebook imports its previously verified Bakšys–Dillies Kneser declarations and preserves the original inverse proof's license. The source comparison checks the original OMA hypothesis by definitional equality. Exact finite enumeration checked 146,352 sliding-window identities and 109,488 central-threshold approximations. Separate enumerations checked the directed edit inequality in 669,920 cases and the interval decomposition in 119,700 small-prime cases.

A release-time search covered DeepMind issues and pull requests, Open Math Agents and the personal notebook. Left to Solve indexed 28,230 records and listed the \(1.01\) variant under Green 39. The sparse inverse theorem is an input credited above. [Green 39 issue](https://github.com/google-deepmind/formal-conjectures/issues/1595) · [Indexed variant](https://github.com/lefttosolve2/open-math-agents/pull/13768).
