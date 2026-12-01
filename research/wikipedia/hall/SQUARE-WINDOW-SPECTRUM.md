# Hall gaps near squares

Write $D=y^2-x^3$ for integers $x,y$. Suppose $a\to+\infty$, $D\ne0$ and $100|x-a^2|^3\le a^2$. The finite limits of $D/|x|^{3/4}$ over all such sequences are exactly
$$
 \left\{\pm\sqrt{\frac{8k^3}{27}}: k=1,2,3,\ldots\right\}.
$$
Both signs of the least absolute limit $\sqrt{8/27}$ occur. For every individual input in the window with $a\ge4$ and $D\ne0$, the finite bound $|x|^{3/4}\le200|D|$ gives the original strict comparison $|D|>(1/200)|x|^{1/2}$. The window restricts $x$ to a neighborhood of width $O(x^{1/3})$ around a square. The general Hall conjecture remains open. [Spectrum and strict Hall comparison](HallSquareWindowSpectrum.lean) · [Uniform bound](HallSquareWindowBound.lean) · [Pinned Hall predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/Hall.lean)

For $b=x-a^2$ put $B=8a^4+12a^2b+3b^2$. The exact identity
$$
 (8a|y|-B)(8a|y|+B)=64a^2D-b^3(8a^2+9b)
$$
forces the first factor to vanish if $100|D|\le a^2$. In the stated window such a $y$ exists exactly when $8a\mid3b^2$. Every such $y$ has integer parameters $u,k$ satisfying
$$
 b=2u,\qquad 2ak=3u^2,\qquad |y|=a^3+3au+k,\qquad D=u^3+k^2.
$$
For $D\ne0$ one has $k>0$. Consequently $27(D-k^2)^2=8a^3k^3$. If $D^2\le Ma^3$ and $a\ge10000M$, the same $k$ satisfies $2k^3\le27M$. [Rounding identity](HallSquareWindowRounding.lean) · [Parameters](HallSquareWindowParameters.lean) · [Divisibility and bounded levels](HallSquareWindowLevels.lean)

For a convergent sequence the finite bound on $k$ sends $k^2/a^{3/2}$ to zero. The resulting limit lies in a finite set of levels. Since $|x|^{3/4}/a^{3/2}\to1$, these are levels for the original signed gap. For the converse choose a nonzero integer $r$, put $k=|r|$, $a=6kt^2$ and $u=2rt$. Then $x=a^2+2u$ and $y=a^3+3au+k$ have $D=8r^3t^3+k^2$. As $t\to+\infty$ they enter the window and attain the level with index $k$ and sign of $r$. [Limit argument](HallSquareWindowLimits.lean) · [Original normalization](HallSquareWindowOriginal.lean) · [Realizing families](HallSquareWindowRealizations.lean)

Jiménez Calvo, Herranz and Sáez study nearest-square gaps near the squares of rational numbers. Their Lemma 2.1 and Theorem 3.1 express the gaps using congruences and polynomial families. This calculation uses integer centers and a second rounding step to obtain the divisibility test and the entire limiting spectrum in the specified window. Danilov’s examples concern the global upper limit on admissible Hall exponents. Laniewski and Müller relate weak Hall bounds to approximation gain and the $abc$ conjecture. The OMA catalog has a separate formalization of Danilov’s result. [Jiménez Calvo, Herranz and Sáez](https://arxiv.org/abs/math/0504579) · [Danilov formalization](https://github.com/lefttosolve2/open-math-agents/pull/62039) · [Laniewski and Müller](https://arxiv.org/abs/2609.35252)

From the pinned Lake environment run `lake env python3 "$runner" HallSquareWindowSpectrum` with the [notebook replay script](../../../scripts/replay-research). The independent Lean 4.33.1 replay rebuilt and kernel-checked the original catalog module and eight notebook modules. All 20 fully qualified axiom reports used only `propext`, `Classical.choice` and `Quot.sound`.
