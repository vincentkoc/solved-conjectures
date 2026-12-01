# A quarter upper bound for the classical Ulam sequence

Let $U$ be the range of the Ulam sequence starting with $1,2$. Each subsequent term is the smallest larger integer with exactly one representation as the sum of two distinct earlier terms. Its upper density satisfies
\[
  \overline d(U)\le \tfrac14.
\]
In fact, for **every** $m,L\ge0$,
\[
  4|U\cap[m,m+L)|\le L+22.
\]
The additive constant $22$ for this coefficient is optimal: $[1,19)$ contains ten terms and has length $18$. For $m\ge115$ the bound improves to $L+15$. The uniform interval estimate also bounds the upper Banach density. Whether the ordinary upper density is positive remains open. [Canonical density and interval theorems](Green7UlamDensityCeiling.lean), [pinned Green 7](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/7.lean), [pinned Erdős 342](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/342.lean)

Hinman, Kuca, Schlesinger and Sheydvasser proved a density ceiling of $6/17$ using the initial Ulam terms through $16$ and blocks of lengths $9$ and $17$. The proof below uses the same obstruction to two distinct representations, with a finite test over longer blocks. Clément and Steinerberger give upper bounds on the growth of the sequence and on small relative gaps. The computed ceiling here concerns the proportion of occupied sites. [Hinman et al., Theorem 2.6](https://msp.org/involve/2019/12-3/involve-v12-n3-p11-p.pdf), [Clément–Steinerberger](https://arxiv.org/abs/2501.16285)

## The seed test

The pinned index-based recurrence implies that $v>2$ belongs to $U$ precisely when there is a unique $0<x<v-x$ with $x,v-x\in U$. This follows by taking the first sequence index whose value reaches or exceeds $v$. Applying the rule through $114$ certifies the following seed set:
\[
 S=\{1,2,3,4,6,8,11,13,16,18,26,28,36,38,47,48,53,57,62,69,72,77,82,87,97,99,102,106,114\}.
\]
If $u\in U$, at most one earlier occupied site $v\ge115$ can satisfy $u-v\in S$. For two such sites there would be two distinct representations. In each, the seed is the smaller summand. [Membership rule](Green7UlamValueRule.lean), [certified prefix and collision constraint](Green7CertifiedSeed.lean)

Read an interval from left to right, giving an occupied site weight four and charging one per site. Track the excess above the total charge since the last restart. When it returns to zero or below, forget the past and restart. While it is positive, an empty site always extends the current word, and an occupied site can extend it only if at most one prior occupied site is at a seed distance. Forgetting the past at a restart only permits more words. [Excursion test](Green7SeedExcursions.lean), [soundness](Green7WindowCertificate.lean), [restart argument](Green7CertifiedWindowBound.lean)

Starting from the empty word, the test examines 44,908 nonempty prefixes whose excess has remained positive. Every branch has returned to nonpositive excess by length $188$ and the largest intermediate excess is $15$. The theorem `excursions_checked` checks the recursive test by kernel reduction. It applies to any binary sequence satisfying this seed constraint. Direct evaluation on the certified initial table treats intervals meeting $[0,115)$, including the interval attaining the constant $22$. [Finite certificate](Green7QuarterExcursionCheck.lean), [all intervals and sharp additive constant](Green7UlamIntervalCounts.lean)

## Verification

From the pinned Formal Conjectures Lake environment, run the notebook’s `scripts/replay-research` on `Green7UlamDensityCeiling`. Independent Lean 4.33.1 replay rebuilt all 8 modules and checked 40 named axiom reports on the development objects, independent objects and pinned host comparison. Every report used only axioms among `propext`, `Classical.choice` and `Quot.sound`. The comparison checked the classical starting values, distinct summands, greedy minimality, the half-open interval convention and both canonical density statements. The input inventory covered 283 pinned upstream sources and 1,415 object components.
