# Interpolating prescribed points in Steiner subline embeddings

Take finite fields \(K,L\) and distinct points \(t,s\in\mathbf P^1(K)\). Require an injection to carry each full \(E\)-subline block through \(t\) to an \(F\)-block and each full \(G\)-block through \(s\) to an \(H\)-block. The source subfields \(E,G\) are proper and have more than two elements. Assume \(|E|=|F|\) and \(|G|=|H|\). Fix the images of any ordered frame of three distinct points. The frame may be chosen independently of the two tested points. In the resulting coordinates prescribe \(x\mapsto y_x\) for an arbitrary set \(A\subseteq K\), and put \(S=\langle A\rangle_{\rm field}\). [Two-pencil classification](Erdos722TwoPencilEmbeddings.lean) · [Normalized frames](Erdos722FramedSublineEmbeddings.lean) · [Interpolation theorem](Erdos722PartialSublineInterpolation.lean)

If the prescribed \(y_x\) extend to a field embedding \(c:S\hookrightarrow L\), that embedding is unique. The number of full injections extending the prescription is \([K:S]\) when \([K:S]\mid[L:c(S)]\), and zero otherwise. Inconsistent assignments admit no injection. When \(|L|\) is a power of \(|K|\), the divisibility condition holds for every such \(c\). These are counts of labelled injections. [Restriction and consistency](Erdos722GeneratedAnchorCoordinates.lean) · [Ambient size criterion](Erdos722AnchorCompatibility.lean)

## The next prescribed image

Suppose the current assignment has a completion. For one additional affine source coordinate \(x\), its possible images form a set of size \(e=[S(x):S]\). Every one of those target points leaves exactly \([K:S(x)]\) full injections. The attainable target points themselves are the images, in the prescribed target chart, of the values of the extending field embeddings at \(x\). [Attainable points and their fibers](Erdos722NextSublinePointImages.lean)

Write \(q=|S|\), \(d=[K:S]\) and \(B=A\cup\{0,1\}\). The unassigned projective points are indexed by \(K\setminus B\). Exactly \(q-|B|\) of them have one possible image. For \(e>1\) dividing \(d\), precisely
\[
\sum_{j\mid e}\mu(j)q^{e/j}
\]
have \(e\) possible images. All other multiplicities have count zero. In particular, if \(e=\ell^{v+1}\mid d\) for prime \(\ell\), the count is \(q^{\ell^{v+1}}-q^{\ell^v}\). The divisor counts come from the unique intermediate finite subfields and Möbius inversion. This is Gauss's classical finite-field degree count applied to the possible next images of actual two-pencil injections. [Geometric spectrum](Erdos722SublineInterpolationSpectrum.lean) · [Prime-power counts](Erdos722PrimePowerOptionCounts.lean) · [Chebolu and Mináč on Gauss’s formula](https://arxiv.org/abs/1001.0409)

## The fourth point of the 17-point system

For a binary \(K\) of order \(16\) and \(L\) of order \(2^n\) with \(4\mid n\), the theorem constructs the \(S(3,5,17)\) and \(S(3,5,2^n+1)\) subline designs. For every pair of distinct source test points and every pair of prescribed frames, exactly four injections pass the tests and carry the frames as specified. Two of the fourteen remaining source points have two possible images and two completions at each image. The other twelve each have four possible images and a unique completion at each image. This includes the 257-point target. [Canonical design witnesses and 257-point theorem](Erdos722FramedFiveBlockDesigns.lean) · [Fourth-point fibers](Erdos722SeventeenPointInterpolation.lean) · [Earlier unframed spectrum](Erdos722SeventeenPointSubdesigns.lean)

Witt's projective subline designs and finite-field embedding counts are classical. Bereg, Levy and Sudborough compute Hamming distances for projective semilinear permutation groups. Here the observed data are three framed images and arbitrary additional prescriptions for two-pencil injections between possibly unequal lines. Historical priority for this interpolation formulation is unestablished. The host question asks for eventual existence at every admissible order for all \(1\le r<k\). The scope here is interpolation in the finite-field subline family with the host's exact block-design predicate. [Bereg, Levy and Sudborough](https://arxiv.org/abs/1511.04494) · [Subline construction](../Erdos722ProjectiveSublines.lean) · [Pinned Erdős 722](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean)

## Replay

In the pinned Formal Conjectures Lake environment, pass `Erdos722FramedFiveBlockDesigns` to the notebook’s `scripts/replay-research`. The independent replay checked all 69 modules and 90 import edges. The 18 new modules matched the strict development objects byte for byte. The audit checked all 69 new declarations, 18 prerequisites and 16 explicit comparisons. Their proofs use only `propext`, `Classical.choice` and `Quot.sound`. The separately compared canonical conjecture retains its existing `sorryAx`.
