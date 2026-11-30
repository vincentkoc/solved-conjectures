# Regular packings with odd block size

For every sufficiently large admissible order $v\equiv1,5\pmod {20}$, there is a Steiner pair design $S(2,5,v)$. Fix **any** such design and **any** group of order $v$. Choose a bijection from its point set to the group uniformly. The probability that all $v$ right translates have pairwise disjoint block families tends to $\exp(-3/20)$, uniformly in both choices. Two translates may share points. Success requires that they share no whole block. [Five-point theorem and canonical rank-$r$ statement](Erdos722FivePointPackingLimit.lean) · [Finite five-point existence construction](Erdos722FiveSpectrum.lean)

More generally, fix $r\ge2$ and put $k=2r+1$. Let $D$ be a family of $k$-sets on a group of order $v$, with $|A\cap B|<r$ for distinct blocks. Its coverage $\alpha=|D|\binom{k}{r}/\binom{v}{r}$ is the fraction of $r$-sets covered by a block. After uniformly relabelling the points, count unordered pairs of disjoint blocks whose images are right translates of one another. Each such pair is counted once, even when several shifts work. The sum over all counts of the absolute differences between their probabilities and the Poisson masses tends to zero, uniformly in $D$ and the group, at the varying mean
$$
\lambda=\alpha^2\frac{r+1}{2\binom{2r+1}{r}}
       =\alpha^2\frac{((r+1)!)^2}{2(2r+1)!}.
$$
Other collisions have vanishing probability. Consequently the packing probability differs from $e^{-\lambda}$ by $o_r(1)$. A complete canonical design has $\alpha=1$. For example, every prescribed $S(3,7,v)$ has limiting packing probability $e^{-2/35}$ along orders where such systems exist. [Uniform laws](Erdos722OddPackingUniformLaw.lean) · [Negligible collisions](Erdos722OddUnmarkedResidual.lean) · [Exact mean comparison](Erdos722OddPairMeanApproximation.lean)

## Counting marked pairs

Writing $P$ for the unordered disjoint source pairs with one chosen orientation, and $T$ for the ordered pairs of disjoint $k$-sets related by a right shift, the finite mean is
$$
\mu=\frac{|P||T|}{\binom vk\binom{v-k}{k}}.
$$
For $K=\binom vk$, $|T|\le Kv$ and $Kv-|T|\le Kk^2+v^{2+\lfloor k/3\rfloor}$. A block can meet at most $k^2$ of its shifts. Repeated images of a block force a nonidentity period, whose order divides the odd integer $k$ and is at least three. The point-link bound for the source gives $0\le |D|^2-2|P|\le |D|k v^{r-1}$. [Target count](Erdos722OddTargetCensus.lean) · [Source count](Erdos722OrientedSourceCensus.lean) · [Error bound](Erdos722OddMeanErrorAlgebra.lean)

Forcing a chosen pair onto a target pair gives the uniform conditional distribution on the relabellings with those two block images. Remembering both blocks matters. In $\mathbb Z/21$, the ten residues $0,\ldots,9$ split into the even residues and their shift by one, or into $\{0,\ldots,4\}$ and its shift by five. A count of unmarked ten-point sets would identify these two target pairs. [Marked size bias](Erdos722MarkedPairSizeBias.lean) · [Conditional independence](Erdos722MarkedFibreIndependence.lean)

Under the conditioning, another pair that touches the exposed points saves a factor of $v$ in the incidence bound unless both its blocks are contained there. A third block cannot fit inside the union of the two exposed source blocks, since it meets each of them in at most $r-1$ points. For a fixed matching between the blocks, an edge with both labels fixed determines the shift. The remaining edges account for the powers of $v$ in the completion bound. Left multiplication preserves the target relation for every group, giving the point-contact estimate also for nonabelian groups. For $v\ge8k$ and $\mu<1$, the finite sum of absolute Poisson errors at mean $\mu$ is at most $4C(k)\mu/[v(1-\mu)]$, with $C(k)$ defined in the proof. [Conditional count](Erdos722OddPinnedCollisionRate.lean) · [Group action](Erdos722RegularPairTargets.lean) · [Coupling constant](Erdos722OddPairCouplingBudget.lean) · [Finite Poisson bound](Erdos722OddPairAtomLaw.lean)

## Scope and verification

The pinned Erdős 722 predicate asks for existence at all sufficiently large admissible orders for each $1\le r<k$. Keevash proved that existence theorem. The results here count bijections for a given partial or complete system with $k=2r+1$. The rank-two specialization also provides existence from the notebook’s five-point construction. The earlier odd-size first-moment bound and the even-size involution law address different counts. For odd block size the leading collisions involve two disjoint blocks and their limiting rate depends only on coverage. [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665) · [Wilson](https://www.sciencedirect.com/science/article/pii/0097316575900679) · [First-moment estimate](https://github.com/vincentkoc/solved-conjectures/pull/927) · [Even-size law](https://github.com/vincentkoc/solved-conjectures/pull/945)

Bender and Canfield studied common edges of randomly embedded graphs. Lu and Székely studied canonical events for random injections. The proof here uses a marked two-block size-bias coupling and the notebook’s Poisson recurrence estimate. The DeepMind source, Left to Solve reductions and OMA entries inspected concern existence and absorption. The searches found no earlier formal statement of this uniform odd-size packing law. [Bender and Canfield](https://mathweb.ucsd.edu/~ebender/reprints/104.pdf) · [Lu and Székely](https://people.math.sc.edu/lu/papers/randinj.pdf) · [Poisson recurrence estimate](Erdos722PoissonAtomStability.lean) · [DeepMind source PR](https://github.com/google-deepmind/formal-conjectures/pull/5495) · [Left to Solve](https://lefttosolve.com/p/Erdos722.erdos_722) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/17505)

Lean 4.33.1 kernel-replayed all 154 notebook modules across 233 direct notebook import edges. A clean independent build reproduced all 30 new objects byte for byte and compiled the existing five-point construction. The other 123 inputs matched their earlier independent objects, sources and dependency hashes before fresh kernel replay. The declaration audit checked 144 new public declarations, 11 prerequisites and nine typed examples, including the literal packing condition, the canonical quantifiers, the five-point and seven-point constants, the empty partial design and the fully exposed pair. Every audited proof used only standard axioms. The host existence declaration retains its original placeholder axiom. The replay checked 282 host source blobs and their qualified objects against the [Formal Conjectures pin](https://github.com/google-deepmind/formal-conjectures/tree/f606af160664c5a10952e9a957b100a1cd45bbeb) and used [the pinned mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).

From the pinned Formal Conjectures Lake environment, set `notebook` to the notebook checkout and run

```bash
lake env python3 "$notebook/scripts/replay-research" Erdos722FivePointPackingLimit
```
