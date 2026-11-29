# Prime Cunningham seeds with a four-factor successor

For either sign, let the first three generated terms be `p, 2p ± 1, 4p ± 3`, with the same sign throughout. There is a constant $c>0$ such that, for every sufficiently large natural $X$, at least $cX/(\log X)^2$ primes $p\le X$ have all three properties below. The same $c$ and cutoff work for both signs.

- The successor has at most four prime factors counted with multiplicity.
- Each prime factor $q$ of the successor satisfies $X^5\le (1024q)^{24}$.
- The third term is composite and divisible by 5.

Consequently, for any prescribed $B$, infinitely many prime seeds have a four-factor-or-better successor with no prime factor at most $B$ and the indicated composite third term. The proof uses the pinned `firstKindTerm` and `secondKindTerm` and Mathlib’s `Nat.IsAtMostAlmostPrime`. Primality of the successor is the missing condition for a Jones chain of exact length two. The earlier prime-seed sieve allows $1152k+117$ factors per prefix term, which gives 2,421 at length two. The new bound specializes to the single successor with terminal divisor five. [Count and infinitude](CunninghamPrimeFourFactorStops.lean.in) · [Sifted-set interpretation](CunninghamFourFactorSeeds.lean.in) · [Earlier factor budget](CunninghamPrimeSeedAlmostPrimes.lean) · [Jones predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

## Sieve

Take $x=h^{48}$, sift through $y=h^{10}-1$ and use Rosser level $D=h^{22}$. For the plus sign restrict $p$ to 3 modulo 5. For the minus sign restrict $p$ to 2 modulo 5. This forces 5 into the third term and keeps it out of the successor. The minus-sign seed 2 gives the prime third term 5, but its successor 3 fails the roughness test at every cutoff used in the proof. A squarefree divisor $d$ built from the remaining odd sifting primes gives exactly one reduced seed class modulo $5d$. Give each companion the weight $\log p$ of its prime seed. Its main mass is $x/4$ and its local density is $1/\varphi(d)$. The finite Rosser remainder is bounded by the sum of the maximal Chebyshev theta errors through $5D$. For $h\ge5$, this range lies below $x^{23/48}$ and eventually below $\sqrt x/(\log x)^A$ for any fixed $A$. Bombieri–Vinogradov bounds the total error by $O(x/(\log x)^2)$. [Residue classes](CunninghamRoughSuccessorClasses.lean) · [Log-weighted progression identity](CunninghamLogSuccessorProgressions.lean.in) · [Rosser remainders](CunninghamSuccessorRosserCount.lean.in) · [Elementary scales](CunninghamLinearSieveScales.lean)

The parameter $\log D/\log(y+1)$ is exactly $11/5$. The calibrated lower linear-sieve function is positive there. Chen's fixed-shift Euler product with shift 5 has the same factors as this sieve, which gives a weighted lower main term of order $x/\log x$. Each seed has weight at most $\log x$, giving the lower count. Five factors each at least $h^{10}$ have product at least $h^{50}>2h^{48}+1$. To cover every natural $X$, bracket it between $h^{48}$ and $(h+1)^{48}$. The inequality $(h+1)^{48}\le 2^{48}h^{48}$ accounts for the uniform roughness factor 1024. [Product normalization](CunninghamNormalizedRosserMass.lean.in) · [Calibration](CunninghamCalibratedRosserMass.lean.in) · [Natural cutoffs](CunninghamFourFactorNaturalCount.lean.in)

These estimates use the classical one-dimensional lower sieve. Stronger almost-prime approximations are known for related questions. Pintz records the Chen-method result that infinitely many primes $p$ have $2p+1$ prime or a product of two primes. The comparison concerns the unrestricted plus-sign companion. The Lean declarations here also impose the terminal class, growing roughness and simultaneous quantitative bounds for the two signs. [Pintz, §11, equations (11.2)–(11.3)](https://www.numdam.org/item/JTNB_2009__21_2_357_0.pdf) · [Jones](https://arxiv.org/abs/1104.1579)

## Replay

The external lower sieve is [ChenTheorem at 11dcca8](https://github.com/lixiang90/chen_theorem/tree/11dcca8fc3ab340358503278c46d72aef072a6e7/formal). Its source targets Lean 4.32.2. The replay checks a digest of the 360 source modules, toolchain file and Lake manifest before applying the compatibility edits needed by Lean 4.33.1. The calibrated linear sieve and the [Bombieri–Vinogradov theorem](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/BombieriVinogradov/FinalEstimate.lean) come from the same revision. Set `CHEN_FORMAL` to its `formal` subdirectory. [Replay driver](replay-four-factor-stops)

~~~sh
export CHEN_FORMAL
runner="$PWD/research/arxiv/1104.1579/replay-four-factor-stops"
(cd "$FC" && lake env python3 "$runner")
~~~

Independent integer arithmetic checked the CRT divisibility criterion for 1,571,440 prime-seed and modulus pairs through $p=10^6$, excluding $p=2$. For the stronger pilot threshold $q^{24}\ge X^5$ at $X=10^6$, the two classes gave 6,329 plus-sign seeds and 6,341 minus-sign seeds, including 15 and 13 successors with exactly four factors respectively. The general lower bound comes from the sieve theorem.

Lean 4.33.1 rebuilt the 13 proof modules and a separate audit module from frozen source. Each passed independent kernel replay. All 66 axiom reports for the 43 audited declarations used only `propext`, `Classical.choice` and `Quot.sound` or a subset. All 282 recursively resolved Formal Conjectures sources, including umbrella files, matched `f606af160664c5a10952e9a957b100a1cd45bbeb`, with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The 360 external modules were individually rebuilt and kernel-replayed.

The live [Jones source](https://github.com/google-deepmind/formal-conjectures/pull/4765) matched the pinned blob `8382591fd9ff1deabdb3cede17fc00dfcb2e73e3`. The [Left to Solve registry](https://www.lefttosolve.com/api/solved?source=deepmind) listed three Cunningham subproblems, including the [Open Math Agents first-kind reduction](https://github.com/lefttosolve2/open-math-agents/pull/25441). Searches of DeepMind, Open Math Agents, the notebook and ChenTheorem found no matching formal theorem with the two terminal classes, four-factor budget and growing roughness. Earlier notebook results treat [prime-started prefixes](https://github.com/vincentkoc/solved-conjectures/pull/427) and [paired prefixes](https://github.com/vincentkoc/solved-conjectures/pull/436).

Codex assisted with the formalization.
