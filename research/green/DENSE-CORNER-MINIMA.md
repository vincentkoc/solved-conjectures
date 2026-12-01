# Exact dense corner minima over all nonzero differences

Let \(G\) be a finite abelian group of order \(N\). For \(A\subseteq G^2\), write \(S_d(A)\) for the base points of the corners \((x,y),(x+d,y),(x,y+d)\). Suppose that \(m=N^2-|A|=Nk+r\), with \(0\le r<N\). Then
\[
 \sum_{d\ne0}|S_d(A)|\ge (N-1)(N^2-3m)+2\bigl(Nk(k-1)+2rk\bigr).
\]
The left side counts ordered corners over all nonzero differences. Dividing by \(N-1\) gives their average when \(N>1\).

For \(G=\mathbb F_2^n\), let \(2\le j\le n\) and \(h=2^{n-j}\). Among **all** sets of size \(N(N-h)\), the minimum of the displayed sum equals
\[
                     N(N-h)(N-2h-1).
\]
Thus the exact finite minimum is attained at every hole density \(2^{-j}\) in this range. The upstream declaration concerns the exponent for the largest count at any single nonzero difference, proved by Fox, Sah, Sawhney, Stoner and Zhao using Mandache's result. [Pinned corner predicate and exponent](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/19.lean) · [Triforce and Corners](https://arxiv.org/abs/1903.04863) · [Existing OMA proof](https://github.com/lefttosolve2/open-math-agents/pull/11544)

## The remainder and equality

Write \(B=G^2\setminus A\). The tripartite graph with coordinates \(x,y,z\) has one hole edge for each of \((x,y)\in B\), \((x,z-x)\in B\), and \((z-y,y)\in B\). The change \(z=x+y+d\) identifies a triangle of occupied edges with a corner of \(A\). The zero difference contributes precisely \(|A|\). This is the standard tripartite encoding of corners. The pointwise proof uses inclusion–exclusion in the spirit of Goodman's triangle count. [Sanders, §4](https://doi.org/10.1017/S0004972719000406) · [Goodman's counting argument](https://doi.org/10.1080/00029890.1959.11989408)

Let \(W\) count triples with exactly two hole edges. For each of the \(3N\) row, column and sum fibres, let \(t\) be its number of holes and put \(D=\sum(t-k)(t-k-1)\). Three times the difference between the corner count and the displayed lower bound equals \(2D+W\). In particular equality holds exactly when each fibre size is \(k\) or \(k+1\) and every two incident hole edges in different coordinate planes complete a hole triangle.

The closure condition admits a subgroup description. For each \((a,b)\in B\) there is a subgroup \(H\le G\) such that its row, column and symbol classes are \(a+H,b+H,a+b+H\). Every row in \(a+H\) has precisely \(b+H\) as its holes. At any symbol in \(a+b+H\) the missing rows are precisely \(a+H\). These conditions are also sufficient for closure. The subgroup may depend on the block. The theorem does not assert attainment at every integer \(m\).

## Sharp quotient models

Let \(\phi:G\to Q\) be a surjection and let both \(\sigma\) and \(u\mapsto u+\sigma(u)\) permute \(Q\). Take a hole at \((x,y)\) exactly when \(\phi(y)=\sigma(\phi(x))\). Each row, column and sum fibre then has the kernel size, and every open wedge closes. This construction lifts a transversal of the quotient addition table. In binary codimension \(j\ge2\), identify the quotient with the additive group of the field of order \(2^j\) and multiply by an element other than \(0\) or \(-1\). [Transversals in group tables](https://www.sfu.ca/~jed/Papers/Davis%20Jedwab%20Wanless%20Wiebe.%20Transversals.%20Preprint.pdf)

The main declarations are `Green19RoundedCornerBounds.profile`, `Green19RoundedCornerBounds.equality`, `Green19CosetCharacterization.iff_closed` and `Green19BinaryCornerMinimum.exact`. From the pinned Lake environment, use `lake env python3 "$runner" Green19BinaryCornerMinimum Green19CosetCharacterization` with the notebook's `scripts/replay-research` as the runner. The two entry points import all twelve modules.

## Verification

Lean 4.33.1 independently rebuilt and kernel-replayed the twelve notebook modules. All 83 named axiom reports matched the development audit and contained only standard axioms. The host comparison checks the pinned declaration, the literal Green 19 direction counts with zero erased, the rounded bound and coset equality conditions, and the extremizing binary family. Direct enumeration also checked the inequality for all 65,536 subsets of the order-four binary grid. Independent receipt SHA-256: `a260dbc7dca0b5943fe68535b8a1799ca2393b98664c1e021a8566cb4c6f4216`.
