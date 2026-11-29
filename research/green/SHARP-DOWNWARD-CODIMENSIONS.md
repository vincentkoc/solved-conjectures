# Sharp codimensions for downward closed doubles

Let $A$ lie in the binary $n$-cube, and suppose $A+A$ is closed under erasing coordinates. Fix $c>0$. At densities strictly above $1/2-c/\sqrt n$, the smallest integer $b$ for which every such double eventually contains an affine subspace of dimension at least $n-b$ is

$$b=\lfloor c\sqrt{2\pi}\rfloor+1.$$

The same integer is a necessary lower bound for the unrestricted guarantee in Green 51. Downward closure supplies the matching upper bound through Kleitman’s sharp diameter theorem. [Codimension equivalence](Green51DownwardCriticalCodimension.lean) · [Unrestricted necessary bound](HAMMING-CRITICAL-COEFFICIENTS.md) · [Finite capacity and extremal families](DOWNWARD-DOUBLE-CAPACITY.md)

## The boundary density

Require $\operatorname{dens}(A)\ge 1/2-c/\sqrt n$, and minimize the dimension of the largest affine flat in $A+A$ over the qualifying families. For $c\ne 1/\sqrt{2\pi}$ and every sufficiently large $n$, the minimum is $n-\lfloor c\sqrt{2\pi}\rfloor-1$. This includes the higher integer endpoints $c\sqrt{2\pi}=2,3,\ldots$. At the first endpoint $c=1/\sqrt{2\pi}$ the minimum is $n-2$ in even dimension and $n-1$ in odd dimension, for every $n\ge2$. In dimensions 100 and 101 the respective minima are 98 and 100. [Attained minima](Green51DownwardCriticalDimension.lean) · [First endpoint](Green51CriticalWindow.lean)

## A moving dimension bound

Let $\Delta(n,d)$ be one half minus the maximum density when the double is downward closed and its largest flat has dimension at most $n-d-1$. Along every sequence with $n\to\infty$, $0<d<n$ and $(d+1)^2/n\to0$,

$$\frac{\sqrt n}{d}\,\Delta(n,d)\longrightarrow\frac1{\sqrt{2\pi}}.$$

This covers fixed positive $d$ and growing $d=o(\sqrt n)$. Put $r=\lfloor(n-d-1)/2\rfloor$ and $m=2r+d+1$. The extremal family is a radius-$r$ ball on $m$ coordinates, with one free coordinate when $m=n-1$. Its deficit from one half is half the mass of the $d$ middle layers of the $m$-cube. For $h_m=\binom m{\lfloor m/2\rfloor}/2^{m+1}$, subtracting adjacent binomial coefficients gives the finite estimate

$$1-\frac{2(d+1)^2}{m}\le\frac{\Delta(n,d)}{d h_m}\le1.$$

Wallis’ estimate gives $\sqrt m\,h_m\to1/\sqrt{2\pi}$. The endpoint result also uses a strict finite bound when $d\ge2$. [Adjacent layers](Green51BinomialLayerLoss.lean) · [Relative deficit](Green51HammingDeficit.lean) · [Moving dimension bound](Green51DownwardCriticalWindow.lean) · [Wallis bound](Green51HammingCenterMass.lean)

Run `lake env python3 /path/to/solved-conjectures/scripts/replay-research Green51DownwardCriticalDimension` from the pinned Formal Conjectures checkout.
