# A constant-ten square gap for asymmetric cyclic bases

Let \(A+A=\mathbb Z/q\mathbb Z\) include diagonal sums and write \(k=|A|\). If \(k\ge10^{216}\) and no reflection preserves \(A\), then
\[
              2q\le(k-1)^2+10,\qquad
              k-\sqrt{2q}\ge1-\frac5{k-1}.
\]
At the rounded size \(k\le\lceil\sqrt{2q}\rceil\), the other inequality \((k-1)^2<2q\) is strict. Thus at most five values of \(q\) are possible for each \(k\). With \(E(N)\) counting moduli \(1\le q\le N\) admitting any such asymmetric full basis,
\[
        E(N)\le (10^{216})^2+2+5\lceil\sqrt{2N}\rceil .
\]
This gives \(E(N)=O(\sqrt N)\). The earlier estimates were an additive error \(1024k^{-1/12}\) and \(E(N)\le32768N^{23/24}\). The finite additive constant in the new counting estimate covers small sizes. [Square gap and inverse-linear bound](Green33SquareGap.lean) · [Five orders per square](Green33SquareGapOrders.lean) · [Earlier estimates](ONE-LABEL-WINDOW.md)

## One deletion at all orders

For \(k\ge10^{216}\) and \(k-\sqrt{2q}\le1+5\cdot10^{-14}\), there is a center \(c\) for which \(C=A\cap(c-A)\) contains all but at most one label. The core is invariant under \(a\mapsto c-a\). At the rounded size an asymmetric basis loses exactly one label, and \(C+C\) misses at most nine residues. These conclusions concern the given basis. Existence of a full basis in either window remains a separate question. [One-deletion theorem](Green33UniversalOneDeletion.lean) · [Core and holes at rounded size](Green33SquareGap.lean)

The earlier odd-order argument gives a surviving possibility at even orders. If every reflection misses two or more labels and \(k^2-2q\le(2+10^{-13})k\), then at one center the residual \(U=A\setminus C\), of size \(u\) very close to \(\sqrt{k}\), has at least \(15u/16\) good labels \(B\) in a coset \(b+H\). Also \(2b-c\notin H\) and \(|H|\le1.25\sqrt k\). Write \(K=2b+H\). Since \(b\) is good, \(K\) contains at least \(7u/8\) targets with ordered core sum count at least \(63u/64\). All ordered pairs from \(B\) also sum into \(K\). Charging these two disjoint kinds of pairs leaves at most \(0.3u^2\) units of twice the unordered surplus outside \(K\) and away from \(c\). [Previous subgroup obstruction](ODD-ONE-LABEL-WINDOW.md) · [Coset charge](Green33CosetCharge.lean)

At most \(256^2\) cyclic shifts have order at most 256, so choose a target \(s\in K\) with \(t=s-c\) of larger order. The shift has \(D\ge63u/64\) starts \(a\in C\) with \(a-t\in C\). Distinct starts \(a,z\) give crossed sums \(a+z-t\). Off \(K\) and away from \(c\), their count costs at least \(100/101\) of a surplus unit per ordered pair. Inside \(K\), fixing \(a\) puts all its partners \(z\) into one coset of \(H\). A section of size \(v\) there gives \(v(v-1)\) ordered sums in \(c+H\) away from \(c\), by reflecting the second label. This coset is disjoint from \(K\). The remaining budget implies \(v\le0.6u\). Counting outside, inside, and at the center now gives
\[
        D^2-2D\le0.6uD+1.01(0.3u^2),
\]
which contradicts the lower bound for \(D\). [Section cost](Green33CosetSections.lean) · [Long-shift pairs](Green33CosetLongPairs.lean) · [Numerical bounds](Green33CosetBudget.lean)

## Why ten and nine appear

The following finite calculation applies in **every finite abelian group**. Suppose the ordinary full basis has exactly one unmatched label \(b\) at a center \(c\). Put \(m=|C|=k-1\), \(h=|G\setminus(C+C)|\), \(t=2b-c\ne0\), and let \(d\) count ordered core differences equal to \(t\). Except possibly at \(2b\) and \(2c-2b\), a core hole and its reflected hole must both be mixed sums involving \(b\). Thus \(h\le d+2\). Removing the surplus at the center leaves at most \(m^2-2|G|+2h+2\) units of twice the unordered surplus. Distinct starts of the shift \(t\) give
\[
 d(d-2)\le2(m^2-2|G|+2h+2),\qquad
 2(2|G|-m^2)+(d-3)^2\le21 .
\]
Integrality gives \(2|G|\le m^2+10\). When \(m^2\le2|G|\), the same inequality gives \(d\le7\) and hence \(h\le9\). For cyclic bases above the one-label window the square gap follows directly from \(k>1+\sqrt{2q}\). [Pair budget with holes](Green33CoreDefect.lean) · [Finite one-label defect](Green33OneLabelCoreDefect.lean)

## Scope and checks

Green asks for unbounded cyclic orders whose basis sizes approach \(\sqrt{2q}\) in relative error. The square gap is an additive restriction. The formal equivalence splits potential witnesses into symmetric bases or asymmetric bases satisfying the square gap. Its left side is definitionally equal to the complete pinned **Green33.green_33** type. The existence of either family remains open. Haanpää treats the finite ordinary and strict sum-cover problems. The present argument uses the notebook’s earlier reflection and short-shift estimates. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49) · [Original issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Formal statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [Haanpää](https://cs.uwaterloo.ca/journals/JIS/VOL7/Haanpaa/haanpaa.html)

For orders 2 through 11, enumeration checked the section and pair-count bounds on 330,488 choices of a maximizing center, shift of order greater than four, and off-center coset, across 2,179 full bases. That finite check used the corresponding long-shift charge rate of 3/5 at cutoff four. A separate enumeration through modulus 44 checked every normalized one-deletion example with \(2q-m^2\ge4\). The 206 examples attained gaps 4, 5 and 6. The optimal finite constant remains undetermined.

The independent Lean 4.33.1 replay of **Green33SquareGapOrders** checks 48 notebook modules. All 23 new axiom reports use at most **propext**, **Classical.choice** and **Quot.sound**. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
