# Affine flats after deleting labels

Let $A$ have $n$ points in a finite binary vector space and suppose $A+A$ contains no linear three-space. Fix an affine $r$-flat $L\subseteq A+A$ with $r\ge3$ and write $q=2^r$. There is a unique smallest subset of $A$ whose double contains $L$. It consists of the $2q$ endpoints of $q$ disjoint pairs, one for each point of $L$. A subset $C\subseteq A$ represents a point of $L$ precisely when $C$ retains both endpoints of its pair. This uses the earlier affine matching theorem and uniqueness of binary pair representations. [Matching](Green51FlatDeletionMatching.lean) · [Unique support](Green51FlatSamplingSupport.lean) · [Earlier matching bound](AFFINE-FLAT-MATCHINGS.md)

## Deletion and completion

Deleting $h$ labels removes at most $h$ points of $L$ from the double. Thus adding a point to an avoider can complete a previously absent flat of dimension $r\ge3$, while preserving the linear three-space exclusion, exactly by filling the single missing site of an old punctured $r$-flat. [Deletion bound](Green51DeletionBudget.lean) · [One-point completion](Green51OnePointFlatCompletion.lean)

For three-spaces there is a test using only the **original** double. Take an avoider $A$ with at least five labels and a fresh point $x$. Define $H$ to consist of all sites outside $A+A$ that are the unique missing point of an affine three-space. Inserting $x$ creates a three-space if and only if $x$ is a sum of three or five distinct old labels, or $x\in A+H$. This gives a geometric version of the localized seven-term criterion. [Geometric insertion test](Green51PuncturedFlatInsertion.lean) · [Odd-sum criterion](LOCALIZED-SEVEN-TERM-SUMS.md)

## Exact sampling counts

Choose an $h$-element deletion set $R\subseteq A$, and put $S_R=|L\cap((A\setminus R)+(A\setminus R))|$. Each prescribed set of $j$ points of $L$ survives for exactly $\binom{n-2j}{h}$ deletion sets, since it needs $2j$ particular endpoints. For $0\le j\le q$ this gives all the binomial moments
$$
\sum_{|R|=h}\binom{S_R}{j}=\binom{q}{j}\binom{n-2j}{h}.
$$
These numbers determine the entire distribution of $S_R$ by downward substitution, starting at $j=q$. In particular exactly $\binom{n-2q}{h}$ deletions preserve $L$ intact. [Marked points and binomial moments](Green51FlatSamplingMoments.lean)

Let $F_r(A)$ count distinct affine $r$-flats in $A+A$. Summing the full-survival count over those flats gives
$$
\sum_{|R|=h}F_r(A\setminus R)=F_r(A)\binom{n-2q}{h}.
$$
If Green's dimension guarantee at density $\alpha$ is at least $r$, and $A$ lies in the binary $d$-cube with $(n-h)/2^d\ge\alpha$, every deletion leaves a represented $r$-flat. Consequently $\binom{n}{h}\le F_r(A)\binom{n-2q}{h}$. In the identity and inequality the upper arguments of the binomial coefficients use natural subtraction, as in Lean. The exact general density guarantee remains open. [Flat counts](Green51FlatSamplingCounts.lean) · [Green 51 implication](Green51FlatGuaranteeCount.lean) · [Pinned problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)
