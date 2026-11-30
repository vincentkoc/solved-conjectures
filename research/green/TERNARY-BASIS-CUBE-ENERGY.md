# The first two collision energies of ternary basis cubes

Let $A=\varphi\{0,1\}^n$ and $B=\psi\{0,1\}^n$ in $\mathbb F_3^n$. Their ordered additive energy $E(A,B)$ counts quadruples $(a,a',b,b')\in A^2\times B^2$ with $a+b=a'+b'$. Write $L=\psi^{-1}\varphi$ in the standard coordinates.

* The largest energy is $6^n$. Equality holds exactly when $L$ has one nonzero entry in each row and column.
* For $n\ge2$, the second largest energy is $34\cdot6^{n-2}$. Equality holds exactly when the nonzero entries consist of a permutation matching and one additional entry. A single coordinate shear realizes it in every such dimension.
* Every pair in dimension $n\ge1$ satisfies $|A+B|\ge (18/17)(8/3)^n$.

The main declarations are `Green26TernaryBasisCubeSpectrum.canonical`, `.attained` and `.support`. They use the pinned `Green26.IsCube` and Mathlib’s `Finset.addEnergy`. For $n=0,1$ every relative basis matrix is monomial. The general Green 26 question asks for a bounded number of basis cubes covering the entire space for every prime. These estimates concern two cubes over the ternary field. [Pinned Green 26](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/26.lean)

## Proof

Lev, Muzychuk and Pinchasi compute the standard cube’s difference multiplicity $w(v)=2^{\#\{i:v_i=0\}}$, its self-energy $6^n$, and the lower bound $(8/3)^n$ for two bases in odd characteristic. Their argument expresses the mixed energy as a sum of products of difference counts. Here the relative basis matrix gives $E=\sum_v w(v)w(Lv)$. [Proposition 1 and Theorem 3](https://arxiv.org/pdf/0812.2613)

Expand $w(Lv)$ over subsets $T$ of rows whose values vanish. Write $W_T$ for the resulting kernel. Choose coordinate projections that identify $W_T$ with its free coordinates. The sum of $w$ over this kernel is at most $C_T=2^{|T|}4^{n-|T|}$. If the kernel is not a coordinate subspace, some omitted coordinate is a nonzero linear form of the free ones. Under the normalized product weights, every fibre of that form has probability at most $1/2$ by conditioning on all but one variable. On its nonzero values the omitted digit contributes one in place of two. The kernel mass is therefore at most $3C_T/4$.

The determinant provides a matching $i\mapsto\sigma i$ in the nonzero support. An extra coefficient $(i,\sigma j)$ forces a non-coordinate kernel whenever $i\in T$ and $j\notin T$, since the selected rows use more than $|T|$ columns. The total of $C_T$ is $6^n$. The oriented cut has exactly $2/9$ of that weight. Its quarter-loss gives $18E\le17\cdot6^n$. A second distinct extra entry has a cut containing a subset outside the first cut, forcing strict inequality. With one extra entry, the two affected coordinates contribute exactly 34 to the energy and each remaining coordinate contributes 6.

For a monomial matrix each coordinate separately covers all three residues in the sum of the two images. Otherwise, Cauchy–Schwarz gives $|A+B|E\ge |A|^2|B|^2=16^n$, and the second-energy estimate yields the claimed support bound. The support coefficient is a lower bound. The sharpness statement concerns the energy.

## Related work

The source credits Alon, Linial and Meshulam for a logarithmic bound on the number of bases, and Yu for four-basis covering over $\mathbb F_3$. The second-energy calculation concerns the multiplicities of two cubes. The overlap check included the canonical statement issue and Green 26 pull requests, the Left to Solve declarations and Open Math Agents. [Alon–Linial–Meshulam](https://meshulam.net.technion.ac.il/files/2021/05/alm.pdf) · [Yu](https://arxiv.org/abs/2510.01300) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1561) · [Left to Solve](https://lefttosolve.com/p/Green26.green_26.variants.open)

## Verification

Lean 4.33.1 freshly rebuilt and independently kernel-replayed all 16 notebook modules. All 82 named axiom reports matched the development objects, replayed objects and canonical comparison, using only axioms among `propext`, `Classical.choice` and `Quot.sound`. The comparison checked the pinned standard cube, its linear images, the literal all-prime covering question and the ordered collision count. The upstream inventory covered 282 sources and 1,410 object components. Enumeration of the invertible matrices in dimensions one, two and three agreed with the classification.
