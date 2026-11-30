# Counting the integral Diophantine triples containing a fixed pair

Fix $0<a<b$ with $ab+1$ a square. Let $T_{a,b}(N)$ count the integers $b<c<N$ for which $\{a,b,c\}$ is an integral Diophantine triple. Define the finite seed set
$$E_{a,b}=\{0\le e\le b: ae+1\text{ and }be+1\text{ are squares}\}$$
and put $L=1+2ab+2\sqrt{ab(ab+1)}$. Then
$$T_{a,b}(N)=\frac{|E_{a,b}|}{\log L}\log N+O_{a,b}(1).$$
The coefficient is positive because zero is always a seed. For $b=a+2$, zero is the only seed. The error bound applies for each fixed pair and all $N>b$. [Bounded remainder](DiophantineOriginalCounting.lean) · [Counting limit](DiophantineFixedPairLimit.lean) · [Gap-two family](DiophantineGapTwoBranches.lean)

## Descent and counting

Write $F(c)$ for DeepMind’s `regularExtension a b c`. Every admissible $c>b$ has a unique representation $F^k(e)$ with $e\in E_{a,b}$. Here $F^k$ denotes iteration. For $r^2=ab+1$, $s^2=ac+1$, $t^2=bc+1$, its predecessor is $u=a+b+c+2abc-2rst$. The identities $(rs-at)^2=au+1$ and $(rt-bs)^2=bu+1$, with both differences positive for ordered entries, give $u\ge0$, $F(u)=c$, and $4ab\,u<c$. Thus the descent terminates. The forward map is strictly increasing and takes every seed above $b$, which makes different seed orbits disjoint. [Descent](DiophantineDescentRoots.lean) · [Unique seed and exponent](DiophantineDistinctBranches.lean)

On each branch the third entries obey the exact recurrence $x_{k+2}+x_k=(4ab+2)x_{k+1}+2(a+b)$. Equivalently for counting purposes, $Lx_k+a+b\le x_{k+1}\le Lx_k+a+b+L$. These inequalities bound $x_k+1$ above and below by positive multiples of $L^k$, uniformly over the finite seed set. Each branch therefore contributes $(\log N)/(\log L)+O_{a,b}(1)$ entries below $N$. Removing its seed changes the count by one. [Branch recurrence](DiophantinePellBranches.lean) · [Finite enumeration](DiophantinePairEnumeration.lean) · [Per-branch discrepancy](DiophantinePairCountingLaw.lean)

## Scope and attribution

The classical formulas for $d_+$ and $d_-$, and Pell recurrences for extending pairs, precede this formalization. The literature for $(k-1,k+1)$ also studies the harder regularity of quadruples. Results counting all triples while the first two entries vary concern a different counting function. [Cipu, Dujella and Fujita on the two extensions](https://dujella.github.io/pdf/CDF_MJM.pdf) · [Dujella and collaborators on the gap-two family](https://dujella.github.io/pdf/k1ksub.pdf) · [Dujella on counting tuples](https://dujella.github.io/pdf/numberlast.pdf)

The pinned `DiophantineTuple.hasUniqueExtension_of_forall` asks whether every larger fourth element is the regular extension. For sorted $a<b<c$, `uniqueness_iff` reduces that question to checking each larger branch entry $y$ with $cy+1$ a square. The branch indices are unbounded. The counting theorem concerns possible third entries of a fixed pair and leaves that fourth-element uniqueness question open. `original_type` compares the literal canonical proposition. `forward_original` also proves that the regular extension is always a genuine larger fourth element under the host’s original hypotheses, in any order. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/DiophantineTuple.lean) · [Canonical comparisons](DiophantineOriginalExtension.lean)

The latter theorem discharges exactly `H1` of Wrosoly’s open reduction at the linked revision. Its `H2` asks for compatibility between distinct larger extensions, and `H3` is the no-quintuple theorem. The following supplemental comparison reads the unmodified reduction as `DiophantinePublishedReduction`. [Open reduction](https://github.com/lefttosolve2/open-math-agents/pull/147956) · [Frozen external source](https://github.com/Wrosoly/open-math-agents/blob/89bfb23f736b1122c6d31b4f448c6bfc660ad94a/reductions/DiophantineTuple.hasUniqueExtension_of_forall.R1.lean)

```lean
import DiophantineOriginalExtension
import DiophantinePublishedReduction

/-! # Forward regular extension in the published reduction -/

namespace DiophantineTuple.RegularDescent

theorem published_forward_input :
    OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1.H1 := forward_original

#print axioms DiophantineTuple.RegularDescent.published_forward_input

end DiophantineTuple.RegularDescent
```

Replay `DiophantineFixedPairLimit` with the [notebook runner](../../../scripts/replay-research) in the pinned Formal Conjectures Lake environment.

The clean Lean 4.33.1 replay built 16 objects, including the unchanged canonical declaration, the frozen OMA reduction and the comparison above. All 32 named axiom reports used only `propext`, `Classical.choice` and `Quot.sound`.
