# Green 82. Prescribing rational zeros of a cosine sum

For a finite set $E$ of prime powers $q=p^j$ with $j\ge1$, put
$$M(E)=2^{[2\in E]}\prod_{p^j\in E}p.$$
There is a set $A$ of $s$ distinct integer frequencies whose cosine sum vanishes at a rational point of reduced denominator $q$ in $[0,1)$ for each $q\in E$ **if and only if** $M(E)\mid 2s$. The construction can take every frequency positive. Each prescribed denominator gives zeros at every reduced numerator. For $s>0$ the literal zero count is therefore at least $\sum_{q\in E}\varphi(q)$. [Pinned Green 82](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/82.lean)

For example, prescribing orders $2,4,9$ gives $M=24$. The possible positive cardinalities are exactly the multiples of twelve. Cardinality two already distinguishes prescription from equality of the full set of orders. For distinct $a,b$, the factor $\cos(\pi(a-b)t)$ of their sum always supplies a zero whose reduced denominator is a power of two. Thus an empty list imposes no restrictions on cardinality, but a two-element frequency set cannot have an empty dyadic spectrum.

## Necessity

Choose $D\ge\max_{a\in A}|a|$. The integer polynomial
$$P(X)=\sum_{a\in A}(X^{D-|a|}+X^{D+|a|})$$
has $P(1)=2s$. At $X=\exp(2\pi i t)$ its value is $2X^D$ times the pinned real cosine sum. Hence a zero at rational $t$ is equivalent to divisibility by $\Phi_q$ for its reduced denominator $q$. Distinct cyclotomic polynomials are relatively prime in the divisibility sense. Evaluating their product at one charges $p$ for each order $p^j$. This is the elementary cyclotomic counting argument behind the first Coven–Meyerowitz tiling condition. At $-1$ the paired coefficients give $-P'(-1)=D P(-1)$, so vanishing there charges a second factor of two. [Coven and Meyerowitz](https://arxiv.org/abs/math/9802122)

## Sufficiency

Construct a set $B$ of digits symmetric about $W/2$ for an even integer $W$. For $q=p^{j+1}$, add the digit progression $0,d,\ldots,(p-1)d$ to $B$. Choose $d=p^j+2q(W+1)$, so the translates are disjoint and $d\equiv p^j\pmod q$. Their integer polynomial acquires a geometric factor vanishing at every primitive $q$th root. Cardinality grows by $p$ and width increases by $(p-1)d$. The increment is even except at $q=2$, where a second binary digit restores even width. Starting from $\{0\}$ gives $M(E)$ elements.

If $M(E)\mid 2s$, one further progression of even step and length $2s/M(E)$ gives $2s$ points. Reflection about the integer centre pairs the points. The centre cannot occur because the set has even size. Translating its upper half to positive frequencies therefore gives $s$ distinct integers and the same reciprocal polynomial. The proof also works at $s=0$. For a nonempty set $A$, the polynomial is nonzero and the exponential is injective on the half-open period, so the upstream natural set cardinality really counts its finitely many zeros there.

## Scope and verification

The unrestricted minimum over all $s$-element sets is the separate Littlewood problem. Bedert proves an asymptotic lower bound. Juškevičius and Sahasrabudhe give an upper construction. The corresponding OMA developments concern those cardinality bounds. The criterion here characterizes which **prescribed** prime-power orders can occur simultaneously. Additional rational and irrational zeros are allowed. [Bedert](https://arxiv.org/abs/2407.16075) · [Juškevičius and Sahasrabudhe](https://arxiv.org/abs/2005.01695) · [OMA lower-bound reduction](https://github.com/lefttosolve2/open-math-agents/pull/12776) · [OMA upper bound](https://github.com/lefttosolve2/open-math-agents/pull/8068) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1737)

The principal declarations are `Green82PrimePowerCosineZeros.attainable_iff`, `Green82PrimePowerCosineZeros.positive_witness`, `Green82RationalZeroCount.totient_lower` and `Green82ExactSpectrumObstruction.two_frequencies`. The independent replay on Lean 4.33.1 checks 11 modules and 56 named axiom reports against the development audit. Its comparison identifies the original frequency sum on $[0,1)$, its natural zero count and the extended-natural infimum. A finite test checked 192 constructions with orders drawn from $2,4,8,3,9,5$. Replay SHA-256 `c6914e1f0990bcf75fdac8d63b9c220e36cbc1b62c683de55d8b4a86e50af66d`. For focused replay use the notebook runner with the three roots `Green82RationalZeroCount Green82ExactSpectrumObstruction Green82PrimePowerCosineZeros`.
