# A fourth-root count in every fixed odd quotient

Fix any odd integer \(p>1\), including a composite. Among the moduli \(1\le q\le N\) divisible by \(p\), at most \(D_p N^{1/4}\) admit an ordinary full basis \(A+A=\mathbb Z/q\mathbb Z\) with no reflection and with \(|A|\le\lceil\sqrt{2q}\rceil\). The constant depends on the divisor. The bound counts moduli admitting a witness. For all moduli combined, the preceding estimate was \(O(\sqrt N)\). [Finite rectangle and fourth-root theorem](Green33QuotientExceptionalCount.lean) · [Preceding constant-ten estimate](SQUARE-GAP.md)

## A character equation with bounded error

Write \(k=|A|\). At sufficiently large rounded exceptions the preceding theorem gives a reflection center \(c\) and a symmetric core \(C=A\cap(c-A)\) of size \(m=k-1\). It has \(h\le9\) holes in \(C+C\), and \(m^2<2q\le m^2+10\). Let \(r_C(t)\) count ordered pairs and \(d_C(t)\) count labels with \(2a=t\). Keep the diagonal correction and set
\[
 E(t)=r_C(t)+d_C(t)-2-m\,\mathbf1_{t=c}.
\]
Its sum is \(m^2-2q\). Since \(r_C(c)=m\), each hole and the center can contribute at most two to its negative mass. Every covered off-center fiber contributes a nonnegative amount. Thus \(\sum_t|E(t)|\le m^2-2q+4h+4\le40\). This estimate works in every finite abelian group. [Signed error and character law](Green33CoreSignedError.lean)

In the quotient \(K=\mathbb Z/p\mathbb Z\), choose \(w\) with \(2w\) equal to the image of \(c\). For each nontrivial character \(\chi\) put \(x_\chi=\sum_{a\in C}\chi(\pi a-w)\). The involution on \(C\) makes \(x_\chi\) real. Evaluating the error at \(\chi\) gives \(|x_\chi^2+x_{2\chi}-m|\le40\); oddness keeps \(2\chi\) nontrivial. [Centered coefficients](Green33CenteredCharacter.lean)

For \(s=\sqrt m\ge42\) the maximum magnitude of the \(x_\chi\) is at most \(s+1\), and every magnitude is at least \(s-1\). With signs \(\sigma_\chi\in\{-1,1\}\), substituting the first estimate back into the quadratic equation gives
\[
 \left|x_\chi-\sigma_\chi s+\frac{\sigma_\chi\sigma_{2\chi}}2\right|\le\frac{21}{s}.
\]
The inverse-square-root precision gives bounded width after squaring. [Two-term estimate](Green33CoreSpectralSigns.lean)

## From signs to integer sizes

For at least one quotient element \(a\), the character sum \(T_a=\sum_{\chi\ne0}\chi(-a)\sigma_\chi\) has magnitude at least one, by orthogonality. Write \(V_a\) for the same transform of \(-\sigma_\chi\sigma_{2\chi}/2\). If \(n_a\) is the size of the centered fiber at \(a\), Fourier inversion shows that the **integer** \(z=pn_a-m\) satisfies
\[
       |z-sT_a-V_a|\le 21(p-1)/s .
\]
Taking norms puts \(m\) within \(63(p-1)\) of \((|z-V_a|/|T_a|)^2\) once \(s\ge21(p-1)\). Also \(|z|\le3p s\). The proof uses only the magnitude of \(T_a\), which avoids choosing an argument for a complex coefficient. [Orthogonality and amplitudes](Green33QuotientMask.lean) · [Integer fiber imbalance](Green33QuotientFiberSignal.lean) · [Square intervals](Green33CoreSquareCenters.lean)

For fixed \(p\) there are finitely many sign patterns and choices of \(a\). At orders through \(N\) the range of \(z\) has length \(O_p(N^{1/4})\). Each resulting interval contains boundedly many integer \(m\), and each \(m\) permits at most five orders by the constant-ten theorem. The finite encoding includes an explicit allowance for all small basis sizes. The same fourth-root rate holds for the union of any fixed finite collection of eligible divisors. [Integer encoding](Green33QuotientSquareEncoding.lean) · [Counting bound](Green33QuotientExceptionalCount.lean)

## Scope and sources

The canonical Green 33 problem asks for unbounded orders with relative error tending to zero in \(k/\sqrt q\). The count here uses the existing rounded asymmetric predicate, a stronger size hypothesis. It allows arbitrary odd fixed divisors and arbitrary ambient orders divisible by them. A divisor growing with \(N\) would require control of \(D_p\). [Pinned Green 33 declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49) · [Rounded predicate](Green33OneLabelExceptionalOrders.lean) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589)

The notebook previously proved the exact order-three discriminant identity at equality in the ordinary full-basis order bound. Here the core can have holes, and the character equation includes their bounded error. Haanpää studies ordinary and strict finite abelian covers. Xu and Zhou study near-perfect linear Lee packings under a different packing hypothesis. [Exact order-three result](ORDER-THREE.md) · [Haanpää](https://cs.uwaterloo.ca/journals/JIS/VOL7/Haanpaa/haanpaa.html) · [Xu and Zhou](https://www.wcc2022.uni-rostock.de/storages/uni-rostock/Tagungen/WCC_2022_paper_29.pdf)

Enumeration through modulus 49 checked 924 normalized one-deletion profiles with \(m^2\le2q\), including 13,824 nontrivial character evaluations in odd quotients and 310 order-three profiles. The scoped Lean 4.33.1 replay of **Green33QuotientExceptionalCount** checks 56 notebook modules. The 18 new axiom reports use at most **propext**, **Classical.choice** and **Quot.sound**. The canonical type comparison checks the original Green 33 declaration and the extra rounded-asymmetry and divisibility predicates. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
