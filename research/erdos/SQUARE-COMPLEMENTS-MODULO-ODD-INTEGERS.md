# Residues of additive complements of the squares

Let \(X_j\to\infty\), and let \(A_j\subseteq[0,X_j]\) represent every integer up to \(X_j\) as \(a+s^2\), with \(s\ge0\). If \(|A_j|/\sqrt{X_j}\to 4/\pi\), then for every fixed odd \(q\ge1\) and every residue \(i\) modulo \(q\),
\[
\frac{|\{a\in A_j:a\equiv i\bmod q\}|}{\sqrt{X_j}}\longrightarrow\frac{4}{\pi q}.
\]
The sets can vary with \(j\). Applied to a single basis, the hypothesis can use the pinned count on \([1,X_j]\). Its basis contains zero, so the finite prefix has exactly one more element. This is a necessary condition at the classical lower-bound constant. Its attainability and the minimum limsup in Erdős 33 remain open. [Pinned Erdős 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/33.lean)

## Finite estimate

Fix one cutoff \(X\), put \(a_i=|A\cap(i+q\mathbb Z)|\), and let \(K(z)\) count ordered pairs \((u,v)\) modulo \(q\) with \(uv=z\). For \(q\) odd, \(q\le X+1\), and every real \(t>0\), set
\[
B=\frac{2(\sqrt X-\sqrt{t^2+2q})}{\pi/(2q)+1/t}.
\]
Every shifted row satisfies \(\sum_j K(j-i)a_j\ge B\), and each class satisfies \(|a_i-|A|/q|\le q|A|-B\). For an odd prime \(p\), the row equals \((p-1)|A|+p a_i\). In particular, when a class is missing, for every \(c<4p/(\pi(p-1))\) and all sufficiently large \(X\), such a cover has at least \(c\sqrt X\) elements. The exceptional class can change with \(X\).

## Proof

Weight each target \(n\) by its number of square roots after translation modulo \(q\), times \(1/\sqrt{X+t^2-n}\). Group the targets and possible roots into progressions. Consecutive square-root increments telescope on the target side. On the root side, an arcsine chord estimate bounds the contribution in each progression, with the endpoint bounded by \(1/t\). Modulo odd \(q\), the change \((b,s)\mapsto(s-b,s+b)\) identifies differences of squares with products and gives the stated row bound.

For real \(f\) on the residues, write \(Tf(i)=\sum_{u,v} f(i+uv)\). The summand at \(u=0\) contributes \(q\sum_i f(i)^2\) to \(\langle f,Tf\rangle\). Each other \(u\) contributes a nonnegative multiple of a sum of squared coset totals over the image of multiplication by \(u\). Center the histogram and use the row lower bound and \(\sum_i(Ta(i)-B)=q(q|A|-B)\) to obtain the discrepancy inequality. Sending \(X\) to infinity for fixed \(t\), then taking \(t\) arbitrarily large, gives every strict row coefficient below \(4q/\pi\).

## Prior work and scope

Cilleruelo’s Theorem 1 gives the classical cardinality lower bound for completions by positive powers. Habsieger extends the estimate to polynomial sets. The present finite argument includes the square zero and tracks each translated modular row. Balasubramanian and Ramana give an improvement under an interval-localization condition on minimum complements. The hypothesis here concerns the residue histogram and requires no interval localization. [Cilleruelo](https://doi.org/10.1006/jnth.1993.1049) · [Habsieger](https://doi.org/10.1006/jnth.1995.1039) · [Balasubramanian and Ramana](https://mathreports.ca/article/additive-complements-of-the-squares/)

Ding, Krause, Sándor, Sun and Zhang bound excess cross representations for positive powers, including a lower bound of order \(N^{3/4-o(1)}\) for squares. Their quantity counts repeated representations. [Cross representations, v6](https://arxiv.org/abs/2512.15407v6)

The finite discrepancy, the prime-class implication, the variable finite-cover limit, and the original-basis limit are in `Erdos33ResidueHistogram.finite_discrepancy`, `Erdos33CriticalSquareComplements.sparse_prime_class`, `Erdos33CriticalSquareComplements.along`, and `Erdos33CriticalSquareComplements.host_critical`.

## Verification

Run the notebook replay command with `Erdos33CriticalSquareComplements` in the pinned Lean 4.33.1 environment. Ten freshly compiled modules passed independent kernel replay. The generated comparison checked the original basis predicate, its positive-prefix convention and the type of the open value declaration. All 55 named reports used subsets of `propext`, `Classical.choice` and `Quot.sound`. Finite checks included every cover through cutoff 15 and five greedy covers at larger cutoffs. They tested 1,356,219 row discrepancies and 3,900 signed test vectors for the quadratic-form estimate. Receipt SHA-256 `fb864e06addd61b9f4121f99b19f662af8919537c65094c32fa3e7ec9aab915a`.
