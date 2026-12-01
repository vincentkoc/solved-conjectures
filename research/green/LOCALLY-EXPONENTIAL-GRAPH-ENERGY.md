# Additive energy of locally exponential permutations

Let $n>1$ and let $f$ be any bijection from $\mathbb Z/n$ to a finite abelian group $G$. The graph $\Gamma_f$ lies in $(\mathbb Z/n)\times G$. For any additive endomorphism $T$ of $G$, put $b=\#\{x:f(x+1)\ne T(f(x))\}$. Its ordinary additive energy satisfies
```math
E(\Gamma_f)+2nb^2\le 3bn^2.
```
In particular, the normalized energy tends to zero whenever $b/n\to0$. This applies to **every** locally exponential permutation with $T(y)=2y$ on any odd cyclic modulus. The recurrence does not require primality. The fourth-iterate condition is used in the host comparison to turn the given function into a bijection.

The more precise bound tests additivity of the successor map $\sigma(y)=f(f^{-1}(y)+1)$. If $L$ counts ordered pairs $(u,v)$ satisfying $\sigma(u+v)\ne\sigma(u)+\sigma(v)$, then $E(\Gamma_f)\le nL$. Equality holds for $f(x)=x+a$ on a cyclic group. Every $S\subseteq\Gamma_f$ satisfies both $|S|^4\le |S+S|nL$ and $|S|^4\le |S-S|nL$. The sharpness statement concerns the coefficient of $nL$.

## Counting difference collisions

For a horizontal offset $h$, label the output difference at $x$ by $g_h(x)=f^{-1}(f(x+h)-f(x))$. For $h\ne0$, this map omits $f^{-1}(0)$. For $h=0$ it is constant. If a map $g$ misses a value, cutting the output cycle between that missing value and any label $y$ shows that $|g^{-1}(y)|$ is at most the number of failures of $g(x+1)=g(x)+1$. Summing squared fibre sizes over $y$ and $h$ gives the ordinary additive energy of the graph. The change of variables $(h,x)\mapsto(f(x),f(x+h)-f(x))$ identifies the total successor failures of the labels with $L$.

Let $B$ contain the $b$ outputs on which $\sigma$ differs from $T$. A failed test has $u$, $v$ or $u+v$ in $B$. There are $bn$ pairs with $u\in B$, at most $(n-b)b$ further pairs with $v\in B$, and at most $(n-b)b$ with $u\notin B$ and $u+v\in B$. This gives the displayed correction term.

## Comparison with Green 100

Helfgott and Juschenko proved that soficity of the Higman group gives order-four permutations on every sufficiently large odd modulus with arbitrarily small fractional recurrence error. The notebook proves an equivalence between the pinned implication and the same implication with $E(\Gamma_f)\le 3\varepsilon n^3$ added to its witness. The original fourth-iterate identity supplies both inverse laws. The result leaves soficity of the Higman group open. [Pinned Green 100](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/100.lean) · [Helfgott and Juschenko](https://arxiv.org/abs/1512.02135) · [OMA proof of the implication](https://github.com/lefttosolve2/open-math-agents/pull/4026)

Kassabov, Kuperberg and Riley construct related order-four maps using variations on Higman's group. The classical Welch–Costas construction concerns exact exponential arrays with distinct slopes in each separation. Here the domain and target have the same cardinality, the error set is arbitrary, and the estimate counts additive quadruples of the entire graph. [Kassabov, Kuperberg and Riley](https://arxiv.org/abs/1712.07191) · [Golomb and Taylor](https://www.sciencedirect.com/science/article/pii/0097316584900153)

Lean 4.33.1 independently rebuilt and kernel-replayed all eight proof modules and checked 34 named axiom reports. The comparison tested the original all-large-odd-moduli quantifiers and the unbundled fourth iterate. A separate finite check verified the energy and defect identities on 5,976 examples, including all permutations for $2\le n\le7$ and 40 enumerations of binary target groups. From the notebook root set `runner="$PWD/scripts/replay-research"` and run `(cd "$FC" && lake env python3 "$runner" Green100OrderFourEnergy Green100ShiftTestSharpness)`.
