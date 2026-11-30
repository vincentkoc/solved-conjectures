# The equilibrium points of same-sign collinear charges

Let $N\ge1$ nonzero point charges in Euclidean three-space have distinct positions on one line, and suppose all their strengths have the same sign. Their Coulomb potential has exactly $N-1$ equilibrium points away from the charges, one in each successive gap. This is Proposition 2.4 of Solomon Huang and Duy Nguyen, who credit G. Jennings, S. Raianu and W. Horn for the calculus argument. The formal count uses the pinned `equilibria` directly and makes no Hessian assumption. [Huang and Nguyen, Proposition 2.4](https://www.fullerton.edu/math/faculty/tmurphy/undergrad-research/hn.final.pdf#page=4) · [Pinned Maxwell declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2607.27197/MaxwellConjecture.lean)

The proof also bounds the location of each zero. Give the line a unit-speed coordinate, change all signs if necessary, and let the gap endpoints $a<b$ have positive strengths $q_a,q_b$. Write $Q_L$ for the sum of strengths at or to the left of $a$, and $Q_R$ for the sum at or to the right of $b$. At the equilibrium $t$ in this gap,
$$
q_a(b-t)^2\le Q_R(t-a)^2,\qquad q_b(t-a)^2\le Q_L(b-t)^2 .
$$
With two charges both inequalities are equalities. A separate existence result allows the strengths of all other charges to have arbitrary signs when the two adjacent endpoint charges are positive.

## Proof

Away from the sources, the gradient vanishes exactly when $\sum_j w_j(x-a_j)=0$ with $w_j=q_j/\lVert x-a_j\rVert^3$. For positive charges, division by the positive total weight expresses $x$ as a weighted average of the source positions. Thus every equilibrium is on the charge line. Alewawa's earlier OMA reduction uses this same gradient formula to give a polynomial bound for collinear signed configurations with nondegenerate equilibria. The factorization through the squared distance in this notebook uses the pinned potential. [Alewawa's reduction](https://github.com/lefttosolve2/open-math-agents/pull/19814) · [Earlier three-charge case](https://github.com/lefttosolve2/open-math-agents/pull/4624)

On the line the signed field is $F(t)=\sum_j q_j(t-s_j)/|t-s_j|^3$. Between consecutive sources each positive-charge term decreases strictly. Within that gap multiplication by $\prod_j(t-s_j)^2$ yields a polynomial with opposite signs at the two endpoints. Only the endpoint charge contributes at its own position. The intermediate value theorem supplies the zero. Comparison of the fields from the two sides with the nearest charge and with the total charge on each side gives the two inequalities. Reindexing by increasing position and reversing the common sign preserve the equilibrium set.

The canonical `maxwell_conjecture.variants.polynomial_bound` asks for universal constants for all distinct configurations in three dimensions with nonzero signed charges and nondegenerate equilibria. The count here specializes both the positions and the signs. The unrestricted polynomial bound remains open. [Source paper](https://arxiv.org/abs/2607.27197) · [Gabrielov, Novikov and Shapiro](https://doi.org/10.1112/plms/pdm012)

## Lean replay

In `Arxiv.«2607.27197».CollinearMaxwell`, `same_sign_collinear_encard` counts the pinned equilibria, `unique_scalar_gap` gives uniqueness on each gap, `exists_gap_zero` allows other signs, and `root_bracket` gives the two distance bounds. The declaration `original_type` compares the unrestricted statement with its literal pinned type.

Independent kernel replay checked nine fresh objects and 26 named axiom reports. All reported axioms belong to `propext`, `Classical.choice`, and `Quot.sound`.

Set `runner` to the absolute path of the notebook's `scripts/replay-research`. From the pinned checkout run

```sh
lake env python3 "$runner" MaxwellRootBrackets
```
