# Codimension at growing Hamming radii

Fix \(K\ge1\) and take \(K\) independent uniform ordered bases of \(\mathbb F_2^n\). Delete one closed radius-\(R\) Hamming ball in each basis, and erase any further set \(T\) with \(2|T|<2^{\lfloor n/4\rfloor}\). Write \(A\) for what remains. Set \(s=2(R+1)-n\), and write \(D\) for the codimension of the largest affine flat in \(A+A\).

There is an explicit constant \(C_K\) such that, with probability tending to one, **every** radius satisfying \(s\ge3\) and \(C_K2^{Ks}\le n\) obeys
\[
 K\bigl(s-\lceil\log_2(s+1)\rceil\bigr)\ \le D \le Ks.
\]
The same basis tuple works for all those radii, every centre tuple and every allowed erasure. Consequently, if \(s\) tends to infinity in this window, \(D/(Ks)\) tends to one in probability, uniformly in the centres and erasures. The window includes \(s\) up to \((\log_2 n-\log_2 C_K)/K\), subject to the parity of \(n\). [Moving and simultaneous formulations](growing-radius-codimension/Green53MesoscopicCodimension.lean) · [Explicit range](growing-radius-codimension/Green53AdmissibleRadii.lean)

## How a missing difference meets a quotient fibre

Fix a surjection \(Q\) onto \(d\) bits. In one chart let \(B\) be zero together with the images of its basis columns. It spans the quotient. If \(|B|/2^d>(s+1)/2^s\), every quotient label is a sum of at most \(s-1\) members of \(B\). This is Lev's sharp spanning-diameter threshold for binary spaces. We apply the notebook's Green 50 formalization directly. Its shortest-word proof uses Kleitman's diameter-two bound on the fibres. [Lev, *Generating binary spaces*](https://www.sciencedirect.com/science/article/pii/S0097316503000189) · [Green 50 proof](AFFINE-SPANNING-DIAMETER.md) · [Projection to a chart](growing-radius-codimension/Green53SpanningSyndromeRadius.lean)

Every fibre of such a quotient therefore meets the antipode shifted by at most \(s-1\) columns. The resulting difference has fewer than \(s\) zero coordinates in this chart, so it is absent from \(A+A\). This argument uses only the necessary distance bound and permits arbitrary further erasures. [Missing differences](growing-radius-codimension/Green53FlipWordOmissions.lean) · [Affine dimension ceiling](growing-radius-codimension/Green53IteratedColumnCovers.lean)

## Counting exceptional bases

For a fixed \(d\), the probability that some surjection has a small alphabet in every chart is at most
\[
 (4\,2^{2^d})^K\left[2^d\left(\frac{s+1}{2^s}\right)^K\right]^n.
\]
There are at most \(2^{dn}\) maps. Each of the \(K\) charts admits at most \(2^{2^d}\) candidate alphabets, and conditioning independent columns to form a basis costs at most four per chart. This gives an unrounded fixed-height result whenever the bracket is strictly below one. For example, with three charts and \(n+4<2(R+1)\), codimension is at least eight with probability tending to one, simultaneously for every centre and arbitrary erasures. [Counting estimate](growing-radius-codimension/Green53GrowingRadiusQuotients.lean) · [Three-chart example](growing-radius-codimension/Green53MovingRadiusLaw.lean)

For growing \(s\), choose \(d=K(s-\lceil\log_2(s+1)\rceil)-1\). The bracket is at most \(1/2\). The explicit size condition absorbs the count of candidate alphabets and allows a union bound over the radii. In the other direction, impose \(s\) zero coordinates in each chart. Their common linear kernel has codimension at most \(Ks\). The exact sumset criterion puts this kernel in \(A+A\) simultaneously for every allowed erasure. The total exceptional probability is eventually at most \(2^{-\lfloor n/8\rfloor}+(n+1)2^{-\lfloor n/2\rfloor}\). [Lower-dimensional section](growing-radius-codimension/Green53ForcedZeroSections.lean) · [Simultaneous probability bound](growing-radius-codimension/Green53RadiusConcentration.lean)

The statements concern Hamming complements in uniformly sampled bases. The unrestricted Green 51 and Green 53 conjectures remain open.

Independent qualification covered 125 notebook sources and 128 kernel objects. Of these, 108 dependency objects matched earlier kernel receipts. The 14 new notebook modules and their 42 named declarations passed independent checks, including direct comparisons with the pinned problems. The audit recorded 439 distinct axiom reports using only the three standard axioms.

## Replay

From the pinned formal-conjectures checkout, with `NOTEBOOK` set to this repository, run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green53MovingRadiusLaw
~~~
