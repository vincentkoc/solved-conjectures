# Sharp relation budgets for binary sumsets

Let $D$ be a set of nonzero binary vectors and write $b=|D|-\dim\langle D\rangle$. For every $c\ge 0$, the first relation budget at which $D$ can meet every linear subspace of codimension at most $c$ is
\[
 b_c=2^{c+1}-c-2.
\]
For instance, three binary linear coordinates separate all directions whenever $b\le 10$. The fifteen nonzero directions in dimension four show that eleven relations suffice for failure. The minimum is the binary blocking-set bound of Mullin and Stanton, stated in the critical-exponent formulation by Oxley. The Lean proof uses projection along missing secants. [Oxley, Chapter III, §4](https://ora.ox.ac.uk/objects/uuid%3A7c99a546-32d3-4206-a3a1-25c60fe7cf72/files/m05e3c0de751ad84ff55ab72e27c183f3) · [Published paper](https://doi.org/10.1007/BF02190499) · [Exact budget equivalence](secants/Green51AllColourBudgets.lean)

## Application to Green 51

For any nonempty $A\subseteq\mathbb F_2^n$ take $D=(A+A)^c$. If $|D|-\dim\langle D\rangle<b_c$, there is a linear map to $\mathbb F_2^c$ whose entire kernel lies in $A+A$. In particular, Green’s maximum affine-subspace dimension in this specific sumset is at least $n-c$. At $b=b_c$, examples in every dimension $(2t+1)(c+1)$ have density $2^{-(c+1)}$ and their sumsets contain no such linear kernel. The examples concern linear kernels. The unrestricted affine-coset guarantee in Green 51 remains open. [Sumset and dimension statements](secants/Green51AllBudgetSumsets.lean) · [Dot-product construction](secants/Green51ProjectiveSumsets.lean)

The same $b_c$ is the first failure of a second universal guarantee. Below it one can choose a set of density at least $2^{-c}$ whose sumset avoids $D$, by taking the separating kernel itself. At the first failure the punctured $(c+1)$-space permits only singletons within that space, of density $2^{-(c+1)}$. [Avoiding-set equivalence](secants/Green51AllDensityBudgets.lean)

## Proof and replay

If two directions have a nonzero sum outside $D$, quotient by their sum. The projection keeps zero outside the image and identifies the two directions. Rank falls by one and nullity cannot increase. Repeat until the nonzero image directions, together with zero, already form a subspace. A terminal rank of $r$ uses $2^r-1$ directions and hence $2^r-1-r$ relations. The budget bound forces $r\le c$, and the terminal coordinates pull back to the original space. [Secant projection](secants/Green51SecantProjection.lean) · [Termination](secants/Green51SecantTermination.lean) · [Pullback](secants/Green51SecantSeparation.lean)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51AllBudgetSumsets Green51AllDensityBudgets` in the pinned Formal Conjectures Lake environment.
