# Prescribed carries in sums of consecutive-length palindromes

Fix a base $g\ge2$. Let $H_g(n,c)$ count the **distinct integers** $a+b$ where $a$ and $b$ are base-$g$ palindromes of lengths $n$ and $n-1$ and the full carry vector equals $c$. Position zero records the carry **out of** the units column. Set $M_g(n)=\max_c H_g(n,c)$ and let $c_*$ have a carry solely at position zero. Both counts have the same exponential growth factor
\[
\lambda_g=\frac1{2\sin(\pi/(4g+2))}<g.
\]
More precisely, there are positive constants $A_g,B_g$ such that for every $n\ge5$,
\[
 A_g\lambda_g^n \le H_g(n,c_*)\le M_g(n)\le B_g\lambda_g^n .
\]
For $g=2$ the factor is the golden ratio. The endpoint lengths here use ordinary base digits with a nonzero most significant digit. The ambient predicate allows zero as in the pinned file. [Growth rate and both finite estimates](Green95OptimalCarryRate.lean), [pinned Green 95](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/95.lean).

## Counting the outputs

Reading the free half-digits alternately from the two palindromes defines a path with $n$ vertices. Its edges give the overlap columns in the order $0,n-2,1,n-3,\ldots$. The unmatched top digit and the uncarried sums on the edges recover the pair. Cilleruelo, Luca and Baxter use reconstruction from the output and block carry vector in their proof of Theorem 1.3. Taking block length one gives the relevant fixed-carry uniqueness. [Original argument, §5.1](https://arxiv.org/pdf/1602.06208#page=39), [literal digit and carry uniqueness](Green95ConsecutivePalindromes.lean).

The matrix $T_{ij}=1_{i+j<g}$ counts an edge with no carry. A prescribed transition permits a subset of this triangle or its reflection through both digit orders. Reversing a decreasing row interchanges a prefix with a suffix of the same length. Induction on edges bounds the number of paths of any given orientation by the count with every triangle in the low orientation. The vector $v_i=\cos((2i+1)\pi/(4g+2))$ is positive, and direct summation gives $Tv=\lambda_g v$. This is the familiar spectrum of the triangle of ones after reversing its columns. [Finite comparison](Green95CarryPathBudgets.lean), [cosine calculation](Green95CarryPathSpectrum.lean), [Strang, §7.1, Example 4](https://math.mit.edu/~gs/linearalgebra/ila5/linearalgebra5_7-1.pdf).

For the lower bound, fix the first four free digits as $(g-1,g-1,0,0)$ and append any path whose adjacent digits sum to less than $g$. The units column carries, the next column absorbs it, and every subsequent carry vanishes. This works in base two, where positive leading digits rule out the completely carry-free construction. Distinct suffixes give distinct integers by the fixed-carry reconstruction. [Construction](Green95OneCarryConstruction.lean), [count of distinct sums](Green95OneCarryOutputs.lean).

## Families of carry vectors

If a family of carry vectors covers at least $\delta g^n$ distinct outputs, it has size at least $K_g\delta(g/\lambda_g)^n$ for $n\ge5$. Every subexponential sequence of families of full carry vectors covers $o(g^n)$ outputs. These statements concern the two specified lengths and include the literal membership in `Green95.sumsOfTwo`. [Finite cost and density limit](Green95FullCarryMenuRate.lean).

Zakharov proved the unrestricted density-zero result. Cilleruelo, Luca and Baxter proved an unrestricted lower bound using variable length gaps and block carries. The equal-length binary sum count of Rajasekaran, Shallit and Smith concerns another pair of lengths. [Zakharov](https://arxiv.org/abs/2402.10808), [Cilleruelo–Luca–Baxter](https://arxiv.org/abs/1602.06208), [Rajasekaran–Shallit–Smith](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2018.54). The comparison includes [the DeepMind statement PR](https://github.com/google-deepmind/formal-conjectures/pull/7875), [the OMA density theorem](https://github.com/lefttosolve2/open-math-agents/pull/3699) and [the OMA lower bound](https://github.com/lefttosolve2/open-math-agents/pull/1836).

## Verification

Lean 4.33.1 replayed 15 new notebook modules independently against DeepMind revision `f606af160664c5a10952e9a957b100a1cd45bbeb`. The generated comparison checked the original `green_95` type, palindrome and sum predicates, carry convention and the scoped theorems. All 121 named axiom reports used only the standard Lean axioms. The replay log SHA-256 is `82bef8db29a8e624148de89cae7d624b15939f65f4ebcf84b0ba4f75ac3e2929`.

An exhaustive finite check covered 21,984 ordered positive-leading palindrome pairs across bases two through five. It verified the path ordering, fixed-carry injectivity, finite count bound and the one-carry lower count on the tested lengths.
