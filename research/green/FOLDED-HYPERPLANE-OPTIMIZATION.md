# Folded-cube edge profiles and popular hyperplanes

For \(A\subseteq\mathbb F_2^n\) put \(r_A(z)=|\{x\in A:x+z\in A\}|\). Fix a minimum size \(K\) and a maximum count \(M\). The finite obstruction is a set \(|A|\ge K\) for which every linear subspace of codimension at most one contains some \(z\) with \(r_A(z)\le M\). The exact test below uses ordered counts, including \(r_A(0)=|A|\).

There is such an obstruction precisely when there are dimensions \(h+t=n\), a spanning minimal odd binary circuit \(C\subseteq\mathbb F_2^h\), and sections \(A_y\subseteq\mathbb F_2^h\), indexed by \(y\in\mathbb F_2^t\), with
\[
 \sum_y |A_y|\ge K,\qquad \sum_y r_{A_y}(v)\le M\quad(v\in C).
\]
The rank identity gives \(|C|=h+1\). A choice of \(h\) basis directions from \(C\) identifies the remaining direction with their sum. This gives the folded cube with its directed edge counts. In dimension zero the singleton circuit gives the loop count directly. A linear form that equals one on every rare direction would yield a hyperplane of entirely popular sums. When that form does not exist, a minimal odd circuit of rare directions supplies the sections. Conversely, an odd circuit meets the kernel of every linear form. The assembled sections therefore obstruct every eligible hyperplane. [Exact test](folded-hyperplane-optimization/Green51RareHyperplaneSections.lean)

Let \(E_h(k)\) be the minimum of \(\sum_{v\in C}r_B(v)\) over \(k\)-point subsets \(B\) of the folded cube. The value is independent of the choice of spanning circuit. For any obstruction, some choice of \(h,t\) and section sizes \(k_y\) satisfies \(\sum k_y\ge K\) and \(\sum_y E_h(k_y)\le(h+1)M\). Conversely a prescribed size profile is sufficient whenever
\[
 \sum_y E_h(k_y)+hL\le(h+1)M,\qquad L=\max_y\min(k_y,2^h-k_y).
\]
In particular, a profile passing the necessary bound at \(M\) produces an actual obstruction at \(M+\lfloor2^h/2\rfloor\). Dividing by the ambient cube size gives an additive error of at most \(2^{-t-1}\). [Necessary bound](folded-hyperplane-optimization/Green51FoldedEdgeMinima.lean) · [Sufficient bound](folded-hyperplane-optimization/Green51FoldedHyperplaneOptimization.lean) · [Invariance](folded-hyperplane-optimization/Green51FoldedSpectrumIsometry.lean)

Each permutation of the \(h+1\) directions is induced by a linear automorphism of the folded cube. Choose a minimizing section at each size. Successively permute its directions in reverse order of the current column totals. The final totals have range at most the largest range of an individual section. Passing to the complement shows that a \(k\)-point section has range at most \(\min(k,2^h-k)\). This applies the classical oppositely ordered matrix rearrangement to actual linear images of binary sections. Coffman and Yannakakis studied the associated matrix permutation problem and the one-pass opposite ordering rule. [Circuit permutations](folded-hyperplane-optimization/Green51FoldedCircuitRelabellings.lean) · [Balanced sections](folded-hyperplane-optimization/Green51BalancedFoldedObstructions.lean) · [Coffman–Yannakakis](https://doi.org/10.1287/moor.9.3.384)

An independent integer check enumerated all 65,814 subsets in dimensions zero through four. For each size it compared the directly optimized hyperplane threshold with the minimum obtained by combining all folded section profiles. The two calculations agreed at every size, including the empty and full sets. The unrestricted Green 51 value remains open.
