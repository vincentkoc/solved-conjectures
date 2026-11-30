# Squares in progressions with polynomially bounded difference

Fix a natural exponent $A$. For every sufficiently large $N$, uniformly in $q$ and $a$, a primitive progression $qn+a$ with $1\le q\le N^A$ contains at most $Q(N;24,1)$ squares among its first $N$ terms. The inequality is strict for $q\ne24$. For difference $24$ the upper bound holds at every $N$ and for every positive starting term coprime to $24$.

If the strong Rudin equality fails at one of these sufficiently large $N$, the maximum is attained and **every** maximizing progression has difference greater than $N^A$. The threshold depends on $A$. The unrestricted supremum over all differences remains open. These statements use the pinned definitions of the counts, nontrivial progressions and their maximum. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/RudinsConjecture.lean)

## Counting roots

Let $\rho(q,a)$ count residues $r\bmod q$ with $r^2\equiv a\bmod q$. The square roots in a progression lie in an interval of integer width at most $\lfloor\sqrt{qN}\rfloor+1$. Recording each root's residue and its interval of length $q$ gives
$$
Q(N;q,a)\le \rho(q,a)\left(1+\left\lfloor\frac{\lfloor\sqrt{qN}\rfloor+1}{q}\right\rfloor\right).
$$

For a primitive residue class there are at most two roots modulo an odd prime power and at most four modulo a power of two. The latter estimate uses the order of five modulo $2^k$. Chinese remaindering then gives $\rho(q,a)^e\le C_e q$ for every natural $e$. Separating the powers of $2$ and $3$ gives the uniform coefficient gap $15\rho(q,a)^2\le32q$ for $q\ne24$. Consequently $Q(N;q,a)\le \tfrac32\sqrt N+2\rho(q,a)$ on those differences. The additive term is $O_A(N^{1/4})$ when $q\le N^A$.

For $24n+1$ the square roots are the positive integers congruent to $1$ or $5$ modulo $6$. The first $6k^2$ terms contain at least $4k$ squares. The comparison with shifted windows uses the enumeration $r_j=3j+1+(j\bmod2)$ and the inequality $r_j^2+r_s^2\le r_{s+j}^2+1$.

## Relation to earlier results

Hajdu and Tengely classify the progressions maximizing the limiting coefficient for a **fixed** difference and starting term. Their Theorem 1 identifies the classical value $\sqrt{8/3}$ for squares. González-Jiménez and Xarles proved the strong Rudin equality for $6\le N\le52$ with no restriction on the difference. The theorem here compares the original integer counts uniformly across polynomially growing differences and arbitrary starting terms. [Hajdu and Tengely](https://d-nb.info/1229902422/34) · [González-Jiménez and Xarles](https://arxiv.org/abs/1301.5122)

The pinned unconditional uniqueness statement at every $N\ge6$ has a known counterexample. The open big-O reduction concerns a uniform bound for the unrestricted maximum. [Uniqueness counterexample](https://github.com/google-deepmind/formal-conjectures/pull/4568) · [Proposed corrected formulation](https://github.com/google-deepmind/formal-conjectures/pull/5512) · [Integer big-O reduction](https://github.com/lefttosolve2/open-math-agents/pull/114078)

## Lean replay

The entry points are `RudinsConjecture.ResidueBounds.polynomial_maximum` and `RudinsConjecture.ResidueBounds.maximizing_difference`. The last module compares the type of the pinned `rudins_conjecture_strong` directly. The independent Lean 4.33.1 build at Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb` replayed the canonical file and four notebook modules. All 25 named axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

From the notebook root, with `FC` set to the pinned project, run

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" RudinPolynomialExtremal)
```
