# Reflection from bounded mixed surplus

Write an ordinary cyclic two-basis in \(\mathbb Z/(2v)\) as \(D=2A\cup(1+2C)\), with literal even and odd layers \(A,C\subseteq\mathbb Z/v\). Let \(e=|A||C|-v\) count the surplus mixed pairs. Along every sequence with \(v\to\infty\) and \(|D|/\sqrt{2v}\to\sqrt2\), for every fixed \(R\) the following hold at every sufficiently late index with \(e\le R\).

* The ordered counts of \(a-c\) are a translate of the ordered counts of \(a+c\), so \(A-C=\mathbb Z/v\). This holds for every inner order. [Mixed profiles and difference coverage](Green33CriticalMixedProfiles.lean)
* If \(v\) is prime, there is an \(s\) such that \(A=s-A\), \(C=(s-1)-C\), and \(D=2s-D\). A shift \(C\mapsto C+h\) preserves ordinary coverage exactly when \(2h=0\). Primality and the surplus bound are tested at each index. [Global reflection and all slides](Green33BoundedPrimeAxes.lean)

## Finite criterion

Suppose \(A+C=G\) in any finite abelian group. Subtract one from each ordered mixed sum count to get \(E(z)\), and from each ordered mixed difference count to get \(F(z)\). Then \(E\ge0\), while \(F\) can equal \(-1\). Put
\[
 T=\{z:E(z)>0\}-\{w:F(w)>0\},\qquad M=\max_{h\ne0}|C\cap(C+h)|,
\]
using zero for the maximum on the trivial group. If \(\binom{|T|}{2}M<|C|\), then \(F(z-t)=E(z)\) for every \(z\), for some \(t\). The surplus \(e=|A||C|-|G|\) gives \(|T|\le e^3\), yielding a test using only the two sizes, group order, and largest translation overlap. [Exact threshold and surplus bound](Green33SparseMixedFactors.lean)

The sum and difference profiles have the same squared norm. Reassociating their mixed counts gives \(\sum_{x\in C}E(w+x)=\sum_{x\in C}F(w-x)\). The incidence bound for reflection centers implies that some \(c\in C\) has at most one center \(t\in T\) with \(t-c\in C\). For every \(z\) with \(E(z)>0\), apply the identity at \(w=z-c\). Its left side is at least \(E(z)\). On the right, each positive term gives a center in \(T\) paired with \(c\), hence its index is uniquely \(t-c\). This proves \(F(z-t)\ge E(z)\) at every positive site. Equality of the full squared norms forces equality there and zero at all remaining sites. [Reassociation and energy](Green33SignedMixedSurpluses.lean) · [Partner count](Green33SparsePartnerCounts.lean) · [Signed profile argument](Green33SparseProfileEquality.lean)

The strict inequality is necessary in this criterion. In \(\mathbb Z/7\), take \(A=\{0,1,3\}\) and \(C=\{0,1,5\}\). Here \(A+C=G\), \(T=\{1,5,6\}\), \(M=1\) and \(\binom{|T|}{2}M=|C|=3\). The residue \(4\) is missing from \(A-C\). This gives a sharp threshold for the test using \(T\); the example makes no optimality claim for the replacement \(e^3\). [Kernel-checked counterexample](Green33SparseThresholdSeven.lean)

## Recovering both reflected factors

Over \(\mathbb F_p\) let \(P_A=\sum_{a\in A}[a]\) be the mask of \(A\) in the group algebra. If \(p^n a=0\) for every \(a\in A\), the Frobenius identity gives \(P_A^{p^n}=|A|[0]\). Thus \(p\nmid|A|\) makes \(P_A\) a unit. Multiplying the profile identity back out and cancelling \(P_A\) gives \(C=t-C\). This supplies both factor reflections when the inner order is a prime power \(p^n\) and both cardinalities are prime to \(p\). At prime inner order the two nonempty proper layers automatically meet this condition. The centered-coordinate and slide conclusions above use the offset bound at prime inner order. [Mask units](Green33PrimePowerMaskUnits.lean) · [Finite reflection](Green33SparseFactorMirrors.lean) · [Prime powers](Green33CriticalFactorMirrors.lean) · [Transfer of translation overlaps](Green33LayerDifferenceScarcity.lean) · [Offset bound](PARITY-OFFSET-RIGIDITY.md)

Shinohara proved factor symmetry for a one-overlapped factorization in every finite abelian group. The earlier notebook bound covers a factor by several reflection centers for general positive surplus. Here the extra overlap hypothesis gives equality of the complete count profiles and the prime-order application for any bounded surplus. [Shinohara, *Thin Lehman matrices arising from finite groups*](https://www.sciencedirect.com/science/article/pii/S0024379511001819) · [Sakuma and Shinohara, Theorem 2.2](https://doi.org/10.1007/s10801-014-0514-9) · [Earlier cover by centers](THREE-RESIDUE-CLASSES.md)

## Verification and scope

An independent enumeration checked the threshold on 44,051 cyclic mixed covers, including 22,286 whose profiles were not translates. The single-partner argument applied in 2,459 cases, including 2,065 with surplus greater than one. The Lean 4.33.1 replay starts at **Green33BoundedPrimeAxes**, covers 57 notebook modules, and prints axioms for 28 declarations in the 12 new files. The canonical comparison starts with an arbitrary ordinary basis in the original even cyclic group. Existence at Green’s limiting coefficient remains open. Codex assisted with the formalization. [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49) · [Replay](../README.md#replay) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613)
