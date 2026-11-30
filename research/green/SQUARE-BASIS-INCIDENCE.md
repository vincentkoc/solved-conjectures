# The Erdős–Newman lower bound for bases of the squares

For every \(\varepsilon>0\), all sufficiently large \(n\), and every finite \(A\subseteq\mathbb N\) with \(\{1^2,\ldots,n^2\}\subseteq A+A\), one has \(|A|\ge n^{2/3-\varepsilon}\). Erdős and Newman proved this exponent in 1977. Green 61 asks for the stronger exponent \(1-o(1)\) under the same covering hypothesis. [Erdős–Newman, §The Set of the Squares and Theorem 3](https://users.renyi.hu/~p_erdos/1977-05.pdf) · [Pinned Green 61](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/61.lean).

The integer estimate supplies an explicit threshold. Put \(C_r=(r^r)^{2^r}\) and \(K_r=2^r C_r\). For each integer \(j\ge0\) and \(n\ge\max(1,K_{j+2})\), every such basis satisfies \(n^{2j+1}\le |A|^{3(j+2)}\). The exponent ratio is \(2/3-1/(j+2)\). [Effective and asymptotic bounds](Green61SquareCoverExponent.lean) · [Divisor estimate](Green61DivisorPowerEnvelope.lean).

## Finite incidence bounds

Let \(w_n(a,c)=\tau(|a-c|)\) for \(0<|a-c|\le n^2\) and zero otherwise. Write \(W_n(A)=\sum_{a,c\in A,\ a\ne c}w_n(a,c)\). For two finite sets with the first \(n\) squares in \(A+B\), the proof gives \(n^2\le |B|(n+W_n(A))\). It selects one ordered pair for each square. A common neighbour \(b\) of \(a<c\) forces \(c-a=(\sqrt{c+b}-\sqrt{a+b})(\sqrt{c+b}+\sqrt{a+b})\). The first factor determines the second and then determines \(b\). This bounds the number of common neighbours separately for each row pair. The estimate also applies with the two sets interchanged. [Square-difference injection](Green61SquareDifferenceDivisors.lean) · [Two-basis bound](Green61SquareBasisMoment.lean).

For a single basis, taking both orientations gives an integer \(t\le\min(n,|A|)\) such that \((2n-t)^2\le |A|(2n-t+W_n(A))\). Here \(t\) counts diagonal pairs among the chosen representations. The finite argument uses the bipartite second-moment method in the graph proof of the Erdős–Newman bound. [Symmetric count](Green61SymmetricSquareIncidence.lean) · [Weighted moment](Green61CommonNeighbourCounts.lean) · [Sudakov's exposition](https://people.math.ethz.ch/~sudakovb/turan100-talk.pdf).

For \(r,m\ge1\), the elementary bound \(\tau(m)^r\le C_rm\) follows by separating primes at \(2^r\). For a smaller prime with exponent \(e\), grouping \(e\) into blocks of \(r\) gives \((e+1)^r\le r^r2^e\). Larger primes absorb the whole factor directly. Combining this bound with \(n^2\le |A|^3(1+\max_{d\le n^2,\ d\ge1}\tau(d))\) gives the asserted threshold.

Exact finite checks covered 141,393 ordered pairs of covering sets for \(0\le n\le3\) inside \(\{0,\ldots,7\}\), including 413 symmetric cases. The elementary divisor estimate was also tested on 8,994 inputs. Earlier Open Math Agents reductions separate the growth question from small \(n\) and give a diagonal passage between quantifiers. [First reduction](https://github.com/lefttosolve2/open-math-agents/pull/49582) · [Small-\(n\) step](https://github.com/lefttosolve2/open-math-agents/pull/59112).

## Verification

Lean 4.33.1 rebuilt and independently kernel-replayed all seven notebook modules. The development and independent runs agreed on 35 named declarations. Each report used only axioms among `propext`, `Classical.choice` and `Quot.sound`. The host comparison checked the exact type of `Green61.green_61`, the allowed nonnegative summands and the square interval, plus the integer, real and finite two-basis estimates. The input audit covered 282 pinned upstream sources and 1,410 object components.
