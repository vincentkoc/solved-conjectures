# Consecutive isolated Cunningham seeds with a gap at most 600M

For each integer $M\ge1$, there is a single multiple $g$ of $M$ with $1\le g\le600M$ having the following property. For **every** finite depth $H$, infinitely many consecutive primes $p,p+g$ each start an exact Cunningham chain of length one for both signs. All of the next $H$ terms from each seed under each sign are composite. The gap is chosen before the isolation depth. For example, the consecutive primes 4957 and 4967 have gap 10 and pass all four tests through depth six. The theorem gives no distinguished value for the recurring gap. [Lean endpoint](CunninghamMaynardIsolatedGap.lean.in) · [Prime tuple and sieve bound](CunninghamMaynardMaskedPairs.lean.in)

The earlier result for two or more consecutive isolated seeds took a general theorem about prime clusters in families of affine forms as an explicit hypothesis. The pair theorem here needs no analytic hypothesis. The unbounded cluster size in that result and the question of arbitrarily many prime returns along a *single* orbit have different quantifiers. Jones's questions about infinitely many prime seeds of each prescribed exact length remain open for lengths at least two. [Earlier consecutive-seed theorem](ConsecutiveIsolatedSeeds.md) · [Single-orbit clusters](ConfinedPrimeClusters.md) · [Pinned chain predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Jones](https://arxiv.org/abs/1104.1579)

## Preserving the residue class

Start with the admissible set of 105 offsets in $[0,600]$ used in the bounded-gaps proof. Replace each offset $h$ by $M(h+1)$. These offsets lie between $M$ and $601M$, retain admissibility, and have pairwise differences divisible by $M$. For a prescribed depth, the earlier masking lemma supplies a class $B\pmod Q$ which forces every unwanted translate and each selected seed’s successors to be composite. At every prime, the chosen seed offsets remain locally admissible on this class. [Scaled tuple](CunninghamMaynardScaledTuple.lean.in) · [Affine mask](CunninghamSeedOrbitMask.lean) · [Original 105-tuple](https://github.com/AxiomMath/PrimeGapsLib/blob/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/NumberTheory/Admissible.lean)

Maynard’s presieve modulus $W$ is squarefree. It eventually contains all primes dividing $Q$, while $Q$ itself can have prime powers. To use the earlier mask, consider a positive-slope affine form $a x+c$ that is composite whenever $x=Qt+B$. If $aQ$ and $aB+c$ were coprime, Dirichlet’s theorem would give arbitrarily large primes on this progression. Hence there is a prime dividing both. This prime either divides $a$ and $c$, or divides $Q$. In both cases it continues to divide the form at every $x$ agreeing with $B$ modulo each prime divisor of $Q$. Taking $x>Q$ makes it a proper divisor. [Primewise transfer](CunninghamPrimeSeedPresieve.lean)

The Chinese remainder theorem gives $v\in\mathbb Z/W\mathbb Z$ represented by a member of $B\pmod Q$ for which each selected translate is coprime to $W$. The positive sieve-sum theorem applies to this particular $v$. The weighted count then produces a parameter $n$ with two prime translates **and** $n\equiv v\pmod W$. The bound $M_{105}>4$ and the ordinary Bombieri–Vinogradov theorem suffice. Passing directly to the final prime-gap inequality would lose the residue condition needed for the masks. [Residue lift](CunninghamMaynardPresieve.lean.in) · [Sieve positivity](https://github.com/AxiomMath/PrimeGapsLib/blob/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/Endgame/MainProp.lean) · [Prime-count witness](https://github.com/AxiomMath/PrimeGapsLib/blob/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/Endgame/ManyPrimes.lean) · [Bombieri–Vinogradov](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/Solution.lean)

Take the first two prime sites in the tuple. Every position between them is either an unsuccessful tuple site or a masked composite. Their gap is thus the difference of consecutive primes. Let the depth and the lower bound for the seed tend to infinity together. Finitely many positive multiples of $M$ fit in the diameter, so one gap recurs for an unbounded set of depths and seeds. [Extraction of the fixed gap](CunninghamPrimeSeedGapWitness.lean)

## Sources and replay

The classification of length one uses both pinned predicates, including nonprimality at the next term. Live DeepMind, Open Math Agents, and Left to Solve searches located the original statements, integer-chain reductions and the prior conditional notebook theorem. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [LTS solved records](https://lefttosolve.com/api/solved?source=deepmind) · [Prior notebook result](https://github.com/vincentkoc/solved-conjectures/pull/461)

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Set `FC` to the pinned Formal Conjectures checkout, `PG` to the PrimeGapsLib source at `1faa7b14e82ddebc2772dfb9153922f01b106477`, and `BV` to the Bombieri–Vinogradov checkout at `7a1748306e026825ed6a5555516cc2f28989b2ac`. Two PrimeGapsLib modules repeat declarations from the BV library. The replay imports the corresponding BV definitions and checks each original body by reflexivity. All other PrimeGapsLib sources and the integer certificate data are used verbatim. [Pinned sieve](https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477) · [Pinned BV manifest](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/lake-manifest.json) · [Replay script](replay-maynard-isolated-gap)

From the notebook root run

```sh
(cd "$BV" && lake build Solution)
export PG
export BV_PATH="$(cd "$BV" && lake env printenv LEAN_PATH)"
export BV_SRC="$(cd "$BV" && lake env printenv LEAN_SRC_PATH)"
runner="$PWD/research/arxiv/1104.1579/replay-maynard-isolated-gap"
(cd "$FC" && lake env python3 "$runner")
```

Lean 4.33.1 rebuilt and independently kernel-replayed the 12 notebook modules. The 282 transitive Formal Conjectures source files matched the pin. The six new modules report only `propext`, `Classical.choice` and `Quot.sound`. The 187-module PrimeGapsLib closure and its integer certificate data match their upstream Git blobs. A separate invocation of the kernel checker replayed each of the 187 modules. The 916 source files underlying the reused BV build match the earlier SHA-256 manifest. [Earlier BV replay](PrescribedTerminalPrimes.md)

Codex assisted with the formalization.
