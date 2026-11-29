# Hamming distances with bounded column incidence

Fix \(K\) binary linear coordinate systems on \(\mathbb F_2^n\) and choose a centre \(c_i\) in each system. Count how many output coordinates, across all \(K\) systems together, read each input bit. If the largest count is \(o(\sqrt n)\) and the \(Kn\) output parities are distinct, the vector
\[
\left(\frac{n-2d_H(b_i x,c_i)}{\sqrt n}\right)_{i=1}^K
\]
at a uniform cube point converges in distribution to \(K\) independent standard normals. The centres can vary with the dimension, and an output parity can read all \(n\) input bits. For fixed real thresholds \(a_i\), the limiting fraction with every reading below \(a_i\) is \(\prod_i\Phi(a_i)\). In particular, the fraction outside every closed Hamming ball of radius \(\lfloor n/2\rfloor\) tends to \(2^{-K}\). [Joint distribution](column-sparse-character-laws/Green53WalshJointFrameLaw.lean) · [Threshold counts](column-sparse-character-laws/Green53HammingThresholdFrequencies.lean)

For overlapping output parities, a scalar projection still has a centred normal limit whenever its variance converges. The common parity contributes its combined signed weight across the systems, so changing the centres can change the limiting variance. [Combined weights](column-sparse-character-laws/Green53WalshFrameProjections.lean) · [Scalar normal limit](column-sparse-character-laws/Green53GaussianFrameReadings.lean)

## Characteristic function estimate

Let \(A\) be a set of distinct nonzero binary parities. Write \(D\) for the maximum number of parities containing one input coordinate. Give each parity \(r\) a weight \(t_r\) of absolute value at most \(w\le1\), with \(2Dw\le1\). For \(X_r=(-1)^{r\cdot x}\),
\[
\left|\mathbb E_x e^{i\sum_r t_r X_r}
       -e^{-\frac12\sum_r t_r^2}\right|
 \le e^{2|A|Dw^3}-1+|A|w^4.
\]
In the product expansion only zero-sum subsets of parities survive averaging. For a nonzero target sum choose one nonzero bit. Every contributing subset contains at least one of the \(D\) parities incident to that bit. Erasing one such parity gives a recursion for weighted subset counts. Inserting a new distinct parity increases the zero-sum mass by a factor of at most \(1+2Dw^3\). The quartic term compares the product of cosines to the Gaussian characteristic function. [Subset recursion](column-sparse-character-laws/Green53WalshCosetRatios.lean) · [Finite comparison](column-sparse-character-laws/Green53SparseCharacteristicComparison.lean)

Gavinsky, Lovett, Saks and Srinivasan give concentration inequalities for read-\(k\) families. Shi, Rioul and Solé give normal approximations for code weight distributions using dual distance. Here three-term dependencies are allowed. Jaber and Kumar study coverings by balls in two arbitrary coordinate systems in connection with Green's Problem 53. The general finite-colouring question remains open. [Read-\(k\) families](https://arxiv.org/abs/1205.1478) · [Code weight distributions](https://perso.telecom-paristech.fr/rioul/publis/201908shirioulsole.pdf) · [Jaber and Kumar](https://arxiv.org/abs/2606.07918) · [Green, Problem 53](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)

## Replay

Run from the pinned formal-conjectures checkout with the notebook path in `NOTEBOOK`.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green53HammingThresholdFrequencies
```
