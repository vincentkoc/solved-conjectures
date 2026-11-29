# Packing Steiner designs around a fixed subsystem

A Steiner design on `v` points can be relabelled many times while fixing each point of a prescribed subsystem. The intersection of every two resulting block families is exactly the entire subsystem. The construction gives 28 copies of an S(3,6,626) sharing an S(3,6,26) with 130 blocks, and 993 copies of an S(3,6,15626) sharing an S(3,6,126) with 16,275 blocks. In each packing the original design is one of the copies. [Finite examples](Erdos722RootedSublinePackings.lean)

## Finite theorem

Let $D$ be an S$(t,k,v)$, and fix a set $U$ of $u$ points. Assume that some block extends outside $U$ and that every such block contains fewer than $t$ points of $U$. Write

$$
\lambda_r=\binom{v-r}{t-r}\big/\binom{k-r}{t-r},\qquad
C=\sum_{r=0}^{t-1}
\binom{u}{r}\frac{\lambda_{r+1}\lambda_r}{\binom{v-u}{k-r}}.
$$

For $t\le k$, suppose $\binom{v-u}{k-r}>2$ for every $r<t$ and $8kmC\le1$. Then there are $m+1$ distinct labelled copies of $D$. Each copy admits a witnessing permutation fixing $U$ pointwise. Every pair has precisely $\{B\in D:B\subseteq U\}$ in common. The one-step theorem can avoid an arbitrary list of $m$ target designs of the same parameters, including targets with different restrictions to $U$. [Packing theorem](Erdos722FixedSubsystemPacking.lean) · [Arbitrary target lists](Erdos722RootedPackingStep.lean)

For $t>0$, $k\ge2t$, $2u\le v$ and $4k\le v$, a uniform sufficient bound is

$$
8kmt\,4^k k!\ \le\ v^{k-2t+1}.
$$

Thus for fixed $t,k$ the number of copies grows at least as a constant times $v^{k-2t+1}$, uniformly in the size of the closed subsystem up to $v/2$. A local S$(t,k,u)$ contained in $D$ implies the closure hypothesis by uniqueness of the block through each $t$-set. [Power-law bound](Erdos722RootedPackingGrowth.lean) · [Closure lemma](Erdos722NestedSublineSubsystems.lean)

## Proof

Choose a random permutation of the free points. Two external blocks can coincide only if their traces on $U$ agree. Given their common trace of size $r$, matching their free parts has probability $1/\binom{v-u}{k-r}$. Force a chosen match by a permutation supported on the old and new images of its free part. A prior match with disjoint source and target free parts survives this operation. Counting the resulting fibres gives the remote-event inequality used by the finite lopsided local lemma. [Forcing argument](Erdos722LopsidedBlockImages.lean) · [Counting form of the local lemma](Erdos722LopsidedAvoidance.lean)

For a fixed free source point and a fixed trace $R$ of size $r$, at most $\lambda_{r+1}$ source blocks contain both and at most $\lambda_r$ target blocks contain $R$. The same bound holds at a free target point with the two roles exchanged. Summing over traces and targets bounds the event weight at any one free point by $mC$. Each event uses at most $k$ source and $k$ target points. Doubling the weights gives local-lemma charges with neighbouring sum at most $4kmC\le 1/2$. Repeated insertion gives the claimed packing. [Flag counts](Erdos722SteinerTraceFlags.lean) · [Point charges](Erdos722BlockImagePointCharges.lean) · [Trace sums](Erdos722FixedTraceCharges.lean)

For the infinite family put $q=5^a$, $a\ge1$. Refine each block of a Witt subline S$(3,q+1,q^2+1)$ by a subline S$(3,6,q+1)$. A chosen master block induces exactly the latter system. The checked lower bound is $1+\lfloor(q^2+1)/424673280\rfloor$ copies, with the subsystem order $q+1$ growing at the same time. The exact finite bound is much stronger at $q=25$ and $125$. [Subline model](Erdos722SublineRefinementModels.lean) · [Checked family and numerical bounds](Erdos722RootedSublinePackings.lean)

| Ambient points | Fixed points | Shared blocks per pair | Per-target point weight $C$ | Certified copies |
| ---: | ---: | ---: | ---: | ---: |
| 626 | 26 | 130 | $37011806/48611717413$ | 28 |
| 15,626 | 126 | 16,275 | $413503823796/19704485985181283$ | 993 |

## Attribution and scope

Lu and Székely's local lemma for random injections includes an unrooted hypergraph-packing theorem. Alon studied packings of partial designs, and Kamčev, Sudakov and Volec treat part-respecting random injections. Teirlinck studied large sets of disjoint Steiner triple systems with holes. These provide the classical context for the forcing method and for packing around a prescribed set. The checked result here is the weighted fixed-trace criterion, its uniform power bound and its explicit subline specializations. [Lu–Székely](https://people.math.sc.edu/lu/papers/randinj.pdf) · [Alon](https://web.math.princeton.edu/~nalon/PDFS/design.pdf) · [Part-respecting injections](https://doi.org/10.1016/J.EJC.2017.06.023) · [Large sets with holes](https://doi.org/10.1002/jcd.3180010108)

DeepMind's declaration asks for one ordinary design for all sufficiently large admissible orders at each $1\le t<k$. This result gives a relative packing for an input design and unconditional families at the indicated subline orders. Every returned design satisfies the upstream `Finset.IsBlockDesign` predicate. Keevash's general existence theorem and the original Witt construction retain their classical attribution. [Pinned Erdős 722 statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665)

The live DeepMind search returned the asymptotic packing statement, and Left to Solve listed steps H2, H3 and H4 of the Erdős 722 reduction. The corresponding Open Math Agents sources concern the host existence theorem. The earlier notebook prescriptions control two designs or a fixed number of companions. The present theorem fixes the entire common subsystem for a growing number of copies. [DeepMind packing statement](https://github.com/google-deepmind/formal-conjectures/pull/4248) · [Left to Solve](https://lefttosolve.com/p/Erdos722.erdos_722) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/17505) · [Earlier companion construction](SimultaneousFivePointIntersections.md)

Independent Lean 4.33.1 verification rebuilt and kernel-replayed all 54 notebook modules. The 11 new objects matched development byte for byte. The 55 new declarations and six imported inputs use only standard axioms. Six typed fixtures checked the pinned host, the ordinary design predicate, pointwise fixing, pairwise equality of the full block intersections, and the numerical and infinite subfamilies.

From the pinned Formal Conjectures Lake environment, run `lake env python3 "$runner" Erdos722RootedSublinePackings`, with `runner` set to the notebook’s `scripts/replay-research`.
