# The critical window for missing binary sums

Let \(H\) be a binary vector space of order \(h\), and let \(B\subseteq H\). Write \(X\) for the number of nonzero elements outside \(B+B\). Consider either of two choices for \(B\).

- Include each point independently with probability \(p\), where \(hp^2/2-\log h\to t\).
- Choose a uniformly random \(k\)-element subset, where \(k^2/(2h)-\log h\to t\).

As \(h\) grows through powers of two, \(X\) has the same limiting law in both models. For every fixed integer \(j\ge0\), writing \(\lambda=e^{-t}\),
\[
 \Pr(X=j)\longrightarrow e^{-\lambda}\frac{\lambda^j}{j!}.
\]
At \(t=0\) the probability of covering every nonzero direction tends to \(1/e\). [Independent sampling](critical-window/Green51CriticalPoissonLaw.lean) · [Uniform cardinality](critical-window/Green51UniformPoissonPointMass.lean)

Place \(H\) in a space of order \(2h\). Adjoin \(B\) in the other coset. The resulting set fails to be a sumset with limiting probability \(1-e^{-\lambda}\). The empty outside row has a vanishing probability and is accounted for exactly in the independent model. Conditional on failure in the fixed-size model, the probability of a unique missing direction tends to \(\lambda e^{-\lambda}/(1-e^{-\lambda})\). Deleting that direction from \(H\) gives a sumset with a root of size \(k+1\) and largest affine flat of codimension two. Distinct outside rows give distinct sumsets. For every \(a<\lambda e^{-\lambda}\), their number eventually exceeds \(a\binom hk\). [Independent hyperplane count](critical-window/Green51CriticalHyperplaneWindow.lean) · [Fixed-size hyperplane count](critical-window/Green51UniformHyperplaneWindow.lean) · [Deletion and affine dimension](critical-window/Green51CriticalAffineSumsets.lean)

For \(r\) distinct nonzero directions, their span divides \(H\) into cosets of size at most \(2^r\). In one such coset, the probability of seeing a forbidden pair has a quadratic term from its \(r|{\rm span}|/2\) distinct edges. Selecting three or more points costs \(O_r(p^3)\) there. Independence across the cosets gives
\[
 \log\Pr(\text{all }r\text{ directions missing})=-rhp^2/2+O_r(hp^3).
\]
The bound is uniform over the choices of directions, including linearly dependent choices. Since \(hp^3\to0\), it determines all factorial moments. Finite alternating sums bound each point probability from both sides. To transfer the result to fixed size, the proof uses monotonicity of each tail \(\{X\ge j\}\) in the row size and bounds the variance of two binomial sizes with means \(k\pm h^{1/3}\). [Uniform log estimate](critical-window/Green51JointAvoidanceLog.lean) · [Point probability bounds](critical-window/Green51PointMassBounds.lean) · [Fixed-size transfer](critical-window/Green51FixedSizeCriticalTails.lean)

Alon and Zamir use the direction matchings to count binary sumsets. Lladser, Potočnik, Širáň and Wilson study diameter two with a fixed number of Cayley generators. Christofides and Markström treat independently sampled generators, with further diameter thresholds due to Christofides, Markström and Savvidou. Godbole, Lim, Lyzinski and Triantafillou use Poisson approximation for random additive bases of intervals and cyclic groups. The declarations here count the missing nonzero sums in elementary abelian binary groups and apply the result to the affine dimension of actual hyperplane examples. [Alon and Zamir](https://web.math.princeton.edu/~nalon/PDFS/sumsets5.pdf) · [Fixed-degree Cayley digraphs](https://dmtcs.episciences.org/articles/588) · [Diameter two](https://arxiv.org/abs/1108.3547) · [Diameter thresholds](https://arxiv.org/abs/2605.29457) · [Random additive bases](https://arxiv.org/abs/1110.1745)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51CriticalHyperplaneWindow Green51CriticalAffineSumsets` in the pinned Formal Conjectures Lake environment.
