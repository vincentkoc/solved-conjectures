# Many balanced representations by a prime plus twice a prime

For all sufficiently large natural numbers $X$, at least $cX$ odd integers $n$ in $X<n\le 2X$ each have at least $X/(2048\log^2(2X))$ distinct representations $n=p+2q$. Both primes belong to $m<p,q\le 2m$, where $m=\lfloor X/3\rfloor$. One admissible constant is
$$
c=(4\cdot1024^2\cdot33^4\cdot2\cdot162^2 e^{30})^{-1}.
$$

The Lean declarations `many_balanced`, `popular_iff` and `mem_balanced` give the explicit bound and its interpretation. Each counted $q$ determines $p=n-2q$. The theorem `positive_proportion` also gives a lower bound on the count of odd inputs satisfying the original existential conclusion. These results are in `Lemoine.RepresentationCounts`.

## Canonical statement and prior work

`original_type` compares the literal type of `Lemoine.lemoine_conjecture` with nonemptiness of its witness set. The conjecture asks for a representation for **every** odd $n>6$. The dyadic lower bound leaves that question open. [Pinned DeepMind declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/Lemoine.lean)

Kiltinen and Young studied the Lemoine problem in 1985. Juhász, Bartalos, Magyar and Farkas report computational verification through $10^{13}$. Their finite range and the positive-proportion theorem have different quantifiers. This contribution formalizes a classical sieve and moment argument. The OMA reductions divide the canonical targets into finite and arithmetic subproblems. [Kiltinen and Young](https://doi.org/10.1080/0025570X.1985.11977184), [Juhász et al.](https://arxiv.org/abs/2304.00024), [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/9112), [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/135112)

## Proof

The central binomial coefficient supplies at least $m/(8\log(2m))$ primes in $(m,2m]$ for sufficiently large $m$. Every ordered pair from this interval contributes one distinct witness to the first moment. Writing $B_X(n)$ for the balanced count and $w_n=B_X(n)\log^2(2X)$, this yields $X^2\le1024\sum w_n$.

For primes $r>3$ up to the sieve cutoff with $r\nmid n$, the residues $0,n/2\pmod r$ are distinct and excluded. The notebook's finite quadratic upper sieve bounds the counts pointwise, with a correction for prime factors of $n$. The fourth moment of $\prod_{r\mid n}(1-1/r)^{-1}$ over $1\le n\le Y$ is at most $Y e^{30}$. Taking the largest $z$ with $z^{32}\le X$ gives $\log(2X)\le33\log(z+1)$ and $z\le m$. It follows that $\sum w_n^2\le33^4\cdot2\cdot162^2 e^{30}X^3$. The contribution from terms with $2048 w_n<X$ is at most half the required first moment. Cauchy–Schwarz on the remaining terms gives the count. [Notebook sieve](../../arxiv/1104.1579/CunninghamSelbergSieve.lean)

## Replay

On the pinned Lean 4.33.1 environment the independent build compiled and kernel-replayed the three canonical modules, both notebook dependencies and all twelve Lemoine modules. All 35 printed identities matched the declarations expected from the source. The 22 local reports and 13 imported reports used only `propext`, `Classical.choice` and `Quot.sound`.
