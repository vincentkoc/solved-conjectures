# Necessary codimensions at the half-density scale

Suppose $c>0$ and an integer $b$ works in the one-half statement of Green 51. In every sufficiently large dimension $n$, every density $\alpha>1/2-c/\sqrt n$ with $\alpha\le1$ must then guarantee a coset of dimension at least $n-b$ in the double. The Hamming-ball examples force

$$b\ \ge\ \lfloor c\sqrt{2\pi}\rfloor+1.$$

This includes the integer endpoints $c\sqrt{2\pi}=d$. Jensen Kohlmeyer and Liam Kruer prove that $\lceil1+256e c^2\rceil$ suffices. These estimates leave a gap between linear and quadratic growth as $c$ increases. The linear lower estimate here comes from the classical Ruzsa–Green construction. [Literal codimension theorem](Green51HammingCriticalCoefficients.lean) · [Kohlmeyer and Kruer, Corollary 1.2](https://liamkruer.com/assets/work/conjectures/problems/green-51/paper/proof.pdf) · [Sanders, Theorem 1.3](https://arxiv.org/abs/1003.5649)

There is a finite statement for both parities. For every $2\le d<n$ there exists a density $\beta\le1/2$ strictly above

$$\frac12-\frac{d}{\sqrt{2\pi n}}$$

such that $F(n,\alpha)\le n-d-1$ for every $\alpha\le\beta$, where $F$ is the pinned `Green51.guaranteedMaxCosetDim`. For example $F(4096,1/2-2/\sqrt{2\pi\cdot4096})\le4093$. The restriction $d\ge2$ matters for the assertion in every dimension. At $d=1$ the exact critical guarantee depends on the parity of $n$. [Finite window](Green51HammingCriticalCoefficients.lean) · [Codimension-one endpoint](Green51CriticalWindow.lean)

## The middle layers

Write $h_m=\binom m{\lfloor m/2\rfloor}/2^{m+1}$, half the central mass. In a row of Pascal's triangle the two largest entries are adjacent. Their sum is the central entry of the next row. Consequently any $d\ge2$ distinct layers of the $m$-cube have combined mass at most $2d h_{m+1}$, by averaging over distinct pairs. Wallis' bound gives $\sqrt m\,h_m<1/\sqrt{2\pi}$; in odd dimension $h_{2k+1}=h_{2k+2}$. [Two-layer inequality](Green51BinomialLayerPairs.lean) · [Mass and Wallis bounds](Green51HammingCenterMass.lean)

Take $r=\lfloor(n-d-1)/2\rfloor$ and $m=2r+d+1$. The ball of radius $r$ in the $m$-cube and its antipode leave exactly $d$ middle layers. The ball therefore has density at least $1/2-dh_{m+1}$. If $m=n-1$, adjoin one free coordinate. This keeps the density and increases the dimension bound by one. In either case the largest coset in the double has dimension at most $n-d-1$. Since $n\le m+1$, the explicit density $\beta=1/2-dh_{m+1}$ exceeds the stated threshold. [Cylinder proof](Green51HammingCylinderDensity.lean) · [Exact Hamming-ball dimension](Green51HammingBallCosets.lean)

For the eventual statement, use the infinite sequence of ranks $n=2r+d+1$ directly. Bounding each of the $d$ layers by the central mass gives a strict obstruction at $d=\lfloor c\sqrt{2\pi}\rfloor$, including $d=0$ and $d=1$. [Proof with the exact host quantifiers](Green51HammingCriticalCoefficients.lean)

Run `lake env python3 /path/to/solved-conjectures/scripts/replay-research Green51HammingCriticalCoefficients` from the pinned Formal Conjectures checkout.
