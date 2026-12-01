# A squared logarithmic omission bound for binary sumset roots

Let $V=\mathbb F_2^n$, $N=2^n$, and let $D$ be a prescribed set of nonzero elements. If $|D|=o(\sqrt N/(\log N)^2)$, then in all sufficiently large dimensions there is a set $W$ with $W+W=V\setminus D$. Let $b_n(D)$ be the smallest size of such a set. Along any sequence of these omissions, $b_{2m+1}(D)/2^{m+1}\to1$, and $b_{2m}(D)/2^m\to c_{\rm even}$, the ordinary binary two-basis coefficient, with $\sqrt2\le c_{\rm even}\le51/32$. Each error tolerance admits one dimension threshold and one size bound for every omission set in its parity class. [Parity estimates and limits](quadratic-omission-budgets/Green51TwoLogarithmParityBounds.lean)

The previous proof charged the largest repair cost to every bin of projected labels, giving a fourth power of the logarithm. To recover two powers, write $q=2^m$ for the field size used in a lift of a fixed seed. Group projected labels by the number of omissions in their fibres. For width $w_i=2^{b+i+6}$ the common subspace costs $q/w_i$ points per repair round. These costs sum to at most $2q/w_0$. The light bin pays at most $dR^2w_0$ further points, where $d=|D|$ and $R$ is the seed size plus two. Each of the other bins pays at most $256d$. There are $O(m)$ bins and $O(m)$ repair rounds. Choosing the first width proportional to $m$, with a constant depending on the seed, leaves enough room whenever $C_{\rm seed}(m+1)^2d\le q$. [Sum of the bin costs](quadratic-omission-budgets/Green51GeometricWidthCharges.lean) · [Choice of width](quadratic-omission-budgets/Green51QuadraticSeedRoom.lean) · [Seed lift](quadratic-omission-budgets/Green51QuadraticSparseMaskLift.lean)

The construction uses the preceding local recoloring and sumset repairs, and the ordinary even and odd basis coefficients use the earlier Wu and Kohlmeyer–Kruer constructions. Alon proved existence of some root up to a constant multiple of $\sqrt{N/\log N}$. The estimates here control its minimum size. Green 51's worst-case affine dimension remains open. [Preceding repair theorem](PRESCRIBED-OMISSIONS-AND-SHORT-ROOTS.md) · [Odd basis coefficient](ODD-BINARY-BASIS-OPTIMUM.md) · [Alon, §4](https://web.math.princeton.edu/~nalon/PDFS/sumset.pdf) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Exact integer checks covered 920 parameter choices, including 690 with positive omission counts and 472 outside the preceding fourth-power budget. The tests used up to 226 bins, checked 49,668 heavy-bin charges and verified the geometric sum and both finite room inequalities.

Independent qualification checked 106 notebook source hashes and 110 kernel objects. There were 95 prior dependency-closed receipts and 15 fresh checks, including the pinned Green 40, 51 and 53 modules and the literal comparison. The 11 new modules matched independently compiled objects byte for byte. All 18 new declarations and 301 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51TwoLogarithmParityBounds
~~~
