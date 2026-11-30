# How much does a covering complement grow after two additions?

Let \(G\) be a finite abelian group of order \(N\), let \(k=\lfloor\sqrt N\rfloor\), and take a uniform \(k\)-element subset \(A\). For every fixed \(0<d<2/3\) and every sufficiently large \(k\), the following holds with probability at least \(1-2/k\), uniformly over the group:
\[
  |T+X+Y|>d\,k\log k
  \quad\text{whenever } A+T=G,\quad |X|\ge k,\quad |Y|\ge k .
\]
All three sets may be chosen after seeing \(A\). Every full cover satisfies \(|T|\ge k\), so this simultaneously bounds \(|T+T+T|\), \(|T+T-T|\) and \(|T-T-T|\). The earlier one-test result gives coefficients below \(1/2\) and applies already to \(T+X\). [Uniform bound](Green39TwoThirdsExpansion.lean) · [One-test theorem](FIXED-AND-ADAPTIVE-CENTRES.md).

For the exact prime, sample size and budget of Green 39, imposing the two-test condition on the existential witness changes the probability by \(o(1)\). Thus its limit is one precisely when the restricted probability tends to one. The existence of any cover with \(|T|\le100k\) remains open in this work. [Source equivalence](Green39ThreeSetSourceWitness.lean) · [Pinned Green 39](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean).

## Short lists and sparse intersections

Suppose \(|T+X+Y|\le m\le k\log k\). For each test set \(S=X,Y\) we have \(|T+S|\le m\) and \(|T|\ge k\). Adjoin zero to \(S\). Starting from the singleton zero, take a maximal family of disjoint translates of the current set \(R\) by elements of the enlarged test set. If there are at least \(b\) translates, retain exactly \(b\) and continue with their union. Otherwise the selected shifts \(F\) give \(S\subseteq F+R-R\). After \(h\) successful steps the union would have \(b^h\) points inside the \(h\)-fold sum of the enlarged test set. Taking \(h=12\) and \(b=\lceil k^{1/8}\rceil\) rules this out by Plünnecke–Ruzsa. In particular the test set lies inside \(hD-hD\) for some \(|D|\le hb+1\), and this container has size at most \(k(\log k)^{O(1)}\). The construction uses the maximal-disjoint-translate argument of Ruzsa and its iteration in Chang's covering method. In related random-sumset work, Alon and Pham construct a catalogue whose members lie inside binary sumsets and use it to study random Cayley graphs. [Finite container](Green39ShortDifferenceContainer.lean) · [Chang](https://math.ucr.edu/~mcc/paper/111%20Freiman.pdf) · [Petridis](https://arxiv.org/abs/1101.3507) · [Alon–Pham](https://arxiv.org/abs/2509.02561).

For a prescribed \(C\), the exact-size sample satisfies \(\Pr(|A\cap C|\ge t)\le\binom{|C|}{t}(k/N)^t\). The catalogue of reflected translates of these containers has logarithmic size \(O(k^{1/8}\log k)\). The factorial in the binomial coefficient then gives, except with probability \(1/k\), fewer than \(2\lceil k^{1/4}\rceil\) points of \(A\) in every reflected translate of either adaptive test set. [Uniform fibre estimate](Green39UniformTestFibres.lean).

For each target \(g\), choose \(f_g(x,y)\in T\) with \(g-x-y-f_g(x,y)\in A\). Every row and column fibre is small by the intersection bound. Choose \(s=\lceil k^{1/3}\rceil\) elements of \(X\) so that each column fibre meets them fewer than 192 times. For fixed \(g,t\) the union of the row fibres over these \(s\) elements has size \(O(sk^{1/4})\). A second \(s\)-element selection from \(Y\) meets every such union fewer than 192 times: the mean is \(O(s^2 k^{1/4}/k)=O(k^{-1/12})\). Both selections follow from exact-size union bounds. Every resulting grid image has size at least \(\lfloor k^{2/3}/100000\rfloor\), so a single final list of \(O(k^{1/3}\log^2 k)\) elements of \(T\) hits all of them. The sums of the three lists form a covering template inside \(T+X+Y\). [Thinning](Green39ThinGridCoordinates.lean) · [Three-list certificate](Green39ThreeSetCoverCompression.lean).

The logarithm of the number of possible templates is \(O(k^{1/3}\log^3 k)\). For \(d<a<2/3\), the fixed-template bound at budget \(d k\log k\) has negative exponent of order at least \(k^{1-a}/\log k\). This absorbs the whole catalogue. That fixed-template estimate uses the Newman inequality recorded in Bollobás, Janson and Riordan, Remark 4.3. [Catalogue inequality](Green39ThreeSetCoverCatalogue.lean) · [Newman](https://doi.org/10.1307/mmj/1028999851) · [Bollobás–Janson–Riordan](https://arxiv.org/abs/0910.3815).

## Upper bound with fixed sets

For \(1<a<b\), every sufficiently large critical group admits prescribed \(T,U\) with \(|U|\ge k\) and
\[
  |T+rU|\le\lceil b k\log k\rceil+(r+3)k \qquad(r\ge0),\qquad
  \Pr(A+T\ne G)\le4k^{1-a}.
\]
Here \(rU\) is the \(r\)-fold sum. The same two sets work for all \(r\). They come from a subgroup and a cyclic segment in its quotient, extending the earlier abelian block construction. In particular the minimum with two unrestricted test sets has lower leading coefficient at least \(2/3\) and upper leading coefficient at most one in probability. The sharp coefficient is undetermined. [Finite fixed pair](Green39SimultaneousFixedCentres.lean) · [Uniform upper rate](Green39RepeatedExpansionUpper.lean) · [Earlier block construction](ABELIAN-TRANSLATE-COVER-WINDOW.md).

## Verification

Lean 4.33.1 independently replayed 21 new modules and checked 36 named axiom reports. Another 64 modules and 115 reports qualified under the dependency-closed receipt from [the earlier covering bound](https://github.com/vincentkoc/solved-conjectures/pull/924). Ten fresh named reports accompanied comparison with the exact pinned declaration. The audit matched 282 upstream sources and 1,405 object components. All reported axioms were among `propext`, `Classical.choice` and `Quot.sound`.

A direct construction at seven cyclic and product groups checked 382 fixed pairs, 3,600 repeated sums and 1,146 exact cover tails. Separate enumeration checked 11,319 maximal packings, 27,161 grid images and 7,819 hypergeometric comparisons. Exact minimization over both test sets covered 597 critical samples and 833,567 true sample–cover pairs at cyclic orders \(3,5,7,9,11,13\) and in the binary group of order eight. The live release search covered DeepMind, Open Math Agents, the personal notebook and 27,855 Left to Solve records. The OMA reduction and first hypothesis concern the minimum covering cost. The three issue-number matches for “three lists” concern Erdős 12, Green 40 and a Green 33 obstruction. [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/116387) · [first hypothesis](https://github.com/lefttosolve2/open-math-agents/pull/133862). Burntgogi proved the separate one-percent variant. Codex assisted with the formalization. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1595) · [One-percent result](https://github.com/lefttosolve2/open-math-agents/pull/13768) · [Replay instructions](../README.md#replay).
