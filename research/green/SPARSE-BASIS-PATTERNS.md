# Translating patterns past Hamming balls in sparse bases

Consider \(K\) invertible binary \(n\times n\) matrices \(b_i\) in a common reference basis. Each output coordinate reads at most \(B\) inputs. Across **all** the matrices, each input occurs in at most \(D\) output coordinates. The centres of the Hamming balls and the \(s\) points of the pattern are arbitrary.

Fix \(K,s,B,D\). At a radius a sufficiently large constant below \(n/2\), at least \(2^n/n^{O_{K,s,B,D}(1)}\) translations place the entire pattern outside every closed ball. At radius \(n/2-c\sqrt n\), for every fixed \(c>0\), a positive fraction of all translations work for all large \(n\). Both estimates hold for every tuple satisfying the incidence assumptions. [Fixed-width theorem](sparse-basis-patterns/Green53BoundedFramePatterns.lean) · [Square-root theorem](sparse-basis-patterns/Green53SparseFrameAsymptotics.lean)

## Finite bounds

Put \(m=Ks\), \(q=2Dm\), \(L=DB+1\), and \(C_A=4\cdot 2^{2^q}(4(q+1)A+1)^q\). Let \(G\) count the translations for which every pattern point avoids the balls and an additional set of \(t\) erased points.

* If \(2R+LDq<n\), then \(2^n\le [C_1(\lfloor\sqrt n\rfloor+1)^q]^L(G+st)\).
* For every integer \(A\ge1\), if \(2R+LD(q+\lfloor(\lfloor\sqrt n\rfloor+1)/A\rfloor)<n\), then \(2^n\le C_A^L(G+st)\).

Taking a two-point pattern shows that the complement of the balls still doubles to the entire cube whenever the bound forces \(G>0\) after erasure. If a covering has one additional colour and each of the other colours lies in one of the balls, that last colour alone has full sumset under the same condition. This treats restricted coverings in Green's Problem 53. Jaber and Kumar prove a result for two arbitrary basis balls, and discuss the many-basis question in their introduction. [Full sumset and last colour](sparse-basis-patterns/Green53ParityBallPatterns.lean) · [Green, Problem 53](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) · [Jaber and Kumar, Theorem 1 and §1.2](https://arxiv.org/abs/2606.07918)

## Proof

Join two input coordinates if they occur together in an output row. A greedy colouring uses at most \(DB+1\) colours. Assign each row to its unique input of highest colour. Once the earlier colours are fixed, each Hamming reading on the next layer becomes an integer linear combination of independent signs. Its coefficients have magnitude at most \(D\). Binary thresholds encode the coefficients, so the central and square-root signing counts apply conditionally at each layer. A counting injection multiplies the retained fractions without requiring the good sets at different stages to be independent. [Orientation](sparse-basis-patterns/Green53SparseIncidenceOrientation.lean) · [Layer count](sparse-basis-patterns/Green53CausalLayerCounts.lean) · [Character expansion](sparse-basis-patterns/Green53SparseCharacterReadouts.lean) · [Central windows](ALIGNED-BASIS-PATTERNS.md)

The paired shear on \(2h\) coordinates sends each \((a_i,b_i)\) to \((a_i+b_i,b_i)\). Each row reads at most two inputs. For every coordinate permutation, the shear can agree with it only on a subspace of codimension at least \(h\). A nonempty selection of the first output positions uses twice as many shear inputs as permutation inputs, leaving a coordinate that detects the selection. Thus the sparse theorem also applies when the agreement codimension grows linearly. [Shear and codimension](sparse-basis-patterns/Green53ThinFrameExamples.lean)

## Replay

In the pinned formal-conjectures environment, run the notebook replay driver with the three endpoints.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" \
  Green53SparseFrameAsymptotics Green53ParityBallPatterns Green53ThinFrameExamples
```
