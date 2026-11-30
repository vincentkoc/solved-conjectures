# Solved conjectures

Lean contributions by [vincentkoc](https://github.com/vincentkoc) to
[Left to Solve](https://lefttosolve.com) / [OMA](https://github.com/GuillaumeBAUD-coder/open-math-agents)
and [formal-conjectures](https://github.com/google-deepmind/formal-conjectures).
AI-assisted; proofs are kernel-checked. Notes are computational evidence, not proofs.
See the [DeepMind proof notebook](research/README.md) for local results and replay instructions.

## Notebook milestones

- **Green 54.** Following Hua, Song and Tudose, the Lean proof establishes the positive Gaussian convexity declaration. For a balanced compact set of Gaussian mass at least 0.99, its tenfold sum contains a compact convex set of mass at least 0.01. [Proof](https://github.com/vincentkoc/solved-conjectures/pull/89)
- **Green 51.** Let a uniform $s$-point subset of the binary cube satisfy $s^2/(2\cdot 2^n)\to\lambda>0$ as $n,s\to\infty$. Deleting $h$ points costs $(e^{-\lambda}+o_{\Pr}(1))hs$ sums uniformly over all deletions of at most $H$ points exactly when $H=o(s)$. [Deletion radius](https://github.com/vincentkoc/solved-conjectures/pull/974)
- **Green 39.** Sample a uniform $k$-point set $A$ modulo a prime $p$, where $k=\lfloor\sqrt p\rfloor$. If a fixed set $T$ of size at most $k(\log k+c)$ covers the group by $A+T$ with probability at least $\rho>0$, then $O_{c,\rho}(k)$ edits turn $T$ into a union of $O_{c,\rho}(1)$ intervals with a common step. The unrestricted covering question remains open. [Fixed-template theorem](https://github.com/vincentkoc/solved-conjectures/pull/978)
- **Erdős 478.** For all large $K$ and then sufficiently large $X$ depending on $K$, more than $1-321\log K/K$ of primes $p\le X$ miss at least $\lceil3K/(4\log K)\rceil$ nonzero residues among $1!,\ldots,(p-1)!$ modulo $p$. [Factorial residues](https://github.com/vincentkoc/solved-conjectures/pull/976)
- **Erdős 722.** Fix any Steiner pair design $S(2,5,v)$ and any group of order $v$. Under a uniform labelling, the probability that all $v$ translates have pairwise disjoint block families tends to $e^{-3/20}$ uniformly as the admissible orders grow. [Regular packings](https://github.com/vincentkoc/solved-conjectures/pull/968)
- **Theta sum.** For every $\varepsilon>0$, the normalized sum $S(p)/p$ admits an approximation with error $o(1)$ along all primes using at most $p^{2/3+\varepsilon}$ signed rational or integer-rounded cells. The previous elementary bound used exponent $3/4$. [Pointwise approximation](https://github.com/vincentkoc/solved-conjectures/pull/979)
- **Jones polynomials.** For every cutoff $H(t)=o((\log t)^2)$ there is a density-one set of prime degrees $q$ such that, for almost all odd $t$, the Jones polynomials of every such degree $q\le H(t)$ are irreducible over $\mathbb Q$. [Prime-degree theorem](https://github.com/vincentkoc/solved-conjectures/pull/971) For each $0<s<2$, the same simultaneous irreducibility holds through $\lfloor\log_2 t\rfloor^s$ for a set of odd composite degrees with positive lower density among all degrees. [Composite degrees](https://github.com/vincentkoc/solved-conjectures/pull/982)
- **Minimum modulus.** If two elements of a valid $n$-element set modulo $N$ differ by an element of additive order three, then $N\ge 3\cdot2^{n-2}$, with strict inequality for $n\ge5$. The quantitative gap satisfies $6(N/3-2^{n-2})\ge n-7$. [Order-three obstruction](https://github.com/vincentkoc/solved-conjectures/pull/984)
- **Lattice-point errors.** The classical Gauss circle estimate gives $E(R)=O(R^{2/3})$ for every sufficiently large real radius. For the Dirichlet divisor problem, the notebook proves $\Delta(x)=O(x^{1/3}(1+\log x)^2)$ for real $x$. [Gauss circle proof](https://github.com/vincentkoc/solved-conjectures/pull/985) · [Divisor-error proof](https://github.com/vincentkoc/solved-conjectures/pull/987)

See the [Green research queue](https://github.com/vincentkoc/solved-conjectures/issues/975) for independently replayed results awaiting a notebook merge.

## External contributions

| Project | Problem/step | Status | PR |
| --- | --- | --- | --- |
| [OMA](https://github.com/lefttosolve2/open-math-agents) | [`Erdos338 triangular`](proofs/open-math-agents/Erdos338.erdos_338.variants.triangular.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.lean) | <img alt="merged" src="https://img.shields.io/badge/merged-238636"> | [#7628](https://github.com/lefttosolve2/open-math-agents/pull/7628) |
| [OMA](https://github.com/lefttosolve2/open-math-agents) | [`Erdős 78 R1.H3 unary padding`](proofs/Erdos78.erdos_78.R1.H3.lean) | <img alt="merged" src="https://img.shields.io/badge/merged-238636"> | [#28055](https://github.com/lefttosolve2/open-math-agents/pull/28055) |
| [OMA](https://github.com/lefttosolve2/open-math-agents) | [`Erdős 78 R1.H2 pointer`](https://lefttosolve.com/p/Erdos78.erdos_78.R1.H2) | <img alt="note" src="https://img.shields.io/badge/note-8250df"> | [#126202](https://lefttosolve.com/p/Erdos78.erdos_78.R1.H2) |
| [OMA](https://github.com/GuillaumeBAUD-coder/open-math-agents) | [`Erdős 338 triangular H2 (Mortenson)`](notes/Erdos338.erdos_338.variants.triangular.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.md) | <img alt="note" src="https://img.shields.io/badge/note-8250df"> | [#60127](https://lefttosolve.com/p/Erdos338.erdos_338.variants.triangular.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2) |
| [OMA](https://github.com/GuillaumeBAUD-coder/open-math-agents) | [`Erdős 697 part ii`](notes/Erdos697.erdos_697.parts.ii.md) | <img alt="note" src="https://img.shields.io/badge/note-8250df"> | [#59714](https://lefttosolve.com/p/Erdos697.erdos_697.parts.ii) |
| [OMA](https://github.com/GuillaumeBAUD-coder/open-math-agents) | [`Erdős 697 part i`](notes/Erdos697.erdos_697.parts.i.md) | <img alt="note" src="https://img.shields.io/badge/note-8250df"> | [#59706](https://lefttosolve.com/p/Erdos697.erdos_697.parts.i) |
| [OMA](https://github.com/GuillaumeBAUD-coder/open-math-agents) | [`Erdős 697 delta_lt`](notes/Erdos697.erdos_697.variants.delta_lt.md) | <img alt="note" src="https://img.shields.io/badge/note-8250df"> | [#59700](https://lefttosolve.com/p/Erdos697.erdos_697.variants.delta_lt) |
| [OMA](https://github.com/GuillaumeBAUD-coder/open-math-agents) | [`A255916 conj. 3 R1.H2`](notes/OeisA255916.conjecture_3.R1.H2.md) | <img alt="note" src="https://img.shields.io/badge/note-8250df"> | [#56352](https://lefttosolve.com/p/OeisA255916.conjecture_3.R1.H2) |
| [OMA](https://github.com/GuillaumeBAUD-coder/open-math-agents) | [`A255916 conj. 2 R1.H2`](notes/OeisA255916.conjecture_2.R1.H2.md) | <img alt="note" src="https://img.shields.io/badge/note-8250df"> | [#56347](https://lefttosolve.com/p/OeisA255916.conjecture_2.R1.H2) |
| [OMA](https://github.com/GuillaumeBAUD-coder/open-math-agents) | [`Green3 Thm 3.12`](proofs/open-math-agents/Green3.green_3.R2.H1.R1.H1.lean) | <img alt="superseded" src="https://img.shields.io/badge/superseded-9a6700"> | [#7150](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7150) |
| [OMA](https://github.com/GuillaumeBAUD-coder/open-math-agents) | [`A262779`](proofs/open-math-agents/oeis-a262779.lean) | <img alt="merged" src="https://img.shields.io/badge/merged-238636"> | [#5722](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/5722) |
| [OMA](https://github.com/GuillaumeBAUD-coder/open-math-agents) | [`A047946`](proofs/open-math-agents/oeis-a047946.lean) | <img alt="merged" src="https://img.shields.io/badge/merged-238636"> | [#5687](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/5687) |
| [OMA](https://github.com/GuillaumeBAUD-coder/open-math-agents) | [`Green3 R2.H1.R1`](proofs/open-math-agents/Green3.green_3.R2.H1.R1.lean) | <img alt="merged" src="https://img.shields.io/badge/merged-238636"> | [#5570](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/5570) |
| [OMA](https://github.com/GuillaumeBAUD-coder/open-math-agents) | [`Green3 R2`](proofs/open-math-agents/Green3.green_3.R2.lean) | <img alt="merged" src="https://img.shields.io/badge/merged-238636"> | [#5203](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/5203) |
| [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | [`Hanna exp. initial values`](https://github.com/google-deepmind/formal-conjectures/pull/8406) | <img alt="duplicate" src="https://img.shields.io/badge/duplicate-6e7781"> | [#8406](https://github.com/google-deepmind/formal-conjectures/pull/8406) |

[index.json](index.json) · [proofs](proofs/) · [update](scripts/README.md) · [MIT](LICENSE)
