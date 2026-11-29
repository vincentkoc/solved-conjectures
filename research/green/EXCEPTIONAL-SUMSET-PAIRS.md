# The size and single-point deletion laws for exceptional binary sets

Let \(H\) be a linear hyperplane of size \(h=2^m\) and choose uniformly among all sets \(S\) containing \(H\) that are not sumsets. The number of points of \(S\) outside \(H\) has total variation distance tending to zero from \(\mathrm{Binomial}(h/2,2/3)\). For \(h\ge8\) the absolute probability error for **every** set of possible sizes is at most
\[
 \frac{1+\binom{h-1}{2}\,7^{h/4}}{(h-1)\,3^{h/2}}.
\]
The theorem uses mathlib's binomial probability measure. In the finite check the event is an arbitrary finite menu of sizes. Both laws have finite support, so these menus give the full total variation distance. [Finite error](boundary-pairs/Green51BinomialError.lean) · [Binomial distribution and uniform limit](boundary-pairs/Green51BinomialSizeLaw.lean)

For each missing nonzero direction \(u\), the outside row \(B\) chooses zero or one point from each of \(h/2\) pairs. Exactly \(\binom{h/2}{k}2^k\) choices have size \(k\). Counting all missing directions overcounts only when a second direction is missing, with a further correction for the empty row. The fixed-hyperplane enumeration controls both errors uniformly in the menu. [Matching profile](boundary-pairs/Green51MatchingProfiles.lean) · [Fixed-hyperplane enumeration](NONSUMSETS-CONTAINING-A-HYPERPLANE.md)

With probability tending to one there is a single \(u\ne0\) missing from \(B+B\), and \(|B|+1<h/2\). Delete \((0,u)\) from \(S\), writing the coordinates as \(\mathbb F_2\times H\). The remaining set is exactly the sumset of \(\{0\}\cup(\{1\}\times B)\). It contains no linear hyperplane. The original \(H\) can be recovered as the unique hyperplane missing just one point. Every other hyperplane has \(h/2\) points on the outside of \(H\), so at least two of its points are missing. [Single deletion](boundary-pairs/Green51SingleDeletion.lean) · [Recovering the hyperplane](boundary-pairs/Green51CrossingHyperplanes.lean) · [Counts of eligible rows](boundary-pairs/Green51TypicalSingleDirection.lean)

Let \(\mathcal H\) be the sets containing a linear hyperplane and \(\mathcal S\) the sumsets. The images from different hyperplanes are disjoint. For every \(\eta<1\), all sufficiently large dimensions have
\[
 |\mathcal S\setminus\mathcal H|>\eta(2h-1)(h-1)3^{h/2}.
\]
Consequently \(\liminf|\mathcal S\setminus\mathcal H|/|\mathcal H\setminus\mathcal S|\ge1\). The proof gives a lower bound on the sumset side. Alon and Zamir proved that the symmetric difference of the two families is small compared with their total size. Their singleton construction and single-direction matching count supply the starting point for this comparison. [Disjoint families](boundary-pairs/Green51NearHyperplaneSums.lean) · [Asymptotic comparison](boundary-pairs/Green51OppositeExceptionLaw.lean) · [Alon–Zamir, *Sumsets in the Hypercube*](https://web.math.princeton.edu/~nalon/PDFS/sumsets5.pdf)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51OppositeExceptionLaw` in the pinned Formal Conjectures Lake environment.
