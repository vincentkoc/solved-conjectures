# Triple profiles in the cyclic ladder

In a finite abelian group of order \(N\), put \(a=|A|\). Let \(T\) count the ordered labels \((x_i,y_j)\) with \(x_i+y_j\in A\) for \(j=i,i+1,i+2\) modulo five. Set \(D=|\{(v-u,w-u):u,v,w\in A\}|\) and \(r_h=|\{v\in A:v+h\in A\}|\). Then
\[
  TD^4 \ge Na^{17}+ND^4\sum_{h\in G}r_h^3(a^2-r_h^2).
\]
Among nonempty sets, equality in \(TD^4\ge Na^{17}\) holds exactly on subgroup cosets. Each coset has \(D=a^2\) and \(T=Na^9\). [Remainder](Green12PuncturedStarCount.lean) · [Equality](Green12SharpProfileCosets.lean)

Green’s requested \(T\ge(a/N)^{15}N^{10}\) follows for \(D^2\le N^3a\). In particular, \(|A-A|^4\le N^3a\) suffices since both profile coordinates are differences. Other sufficient conditions are \(a^5\le N^3\), or \(|A-A|\le Ka\) and \(K^4a^3\le N^3\). The unrestricted density bound remains open. [Thresholds](Green12CanonicalProfileThreshold.lean) · [Size criteria](Green12SparseSupportCriterion.lean) · [Pinned question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/12.lean)

## Counting the tuples

Require all five row labels to meet column zero. After choosing that column, the five translated row labels lie in \(A\). Each remaining column has three required neighbors. For an ordered triple \(t\in A^3\), its number \(R(t)\) of common shifts equals the size of its difference-profile fibre. Thus \(\sum_{t\in A^3}1/R(t)=D\). In a sum over all five row labels each triple occurs \(a^2\) times. Finite Hölder applied to the product of the four completion counts and the four individual reciprocal counts gives the first term. Rooting a bipartite graph and counting completions by common neighborhoods follows the method of Conlon, Fox and Sudakov. [Reciprocal identity](Green12CommonProfileMass.lean) · [Five-row marginals](Green12RootedTripleMarginals.lean) · [Conlon–Fox–Sudakov](https://people.math.ethz.ch/~sudakovb/sidorenko.pdf)

For the second term, set the four other column labels equal to \(u\), and column zero equal to \(u+h\). Three translated row labels must belong to \(A\cap(A-h)\). The other two range over \(A\), except that they may not both belong to \(A-h\), since those tuples were already counted. The column labels recover \(u,h\), making the fibres disjoint. If \(A\) fails closure under \(x-y+z\), some \(0<r_h<a\) gives a positive term. For a coset, a reference point gives \(D\le a^2\). Nine edge labels on a spanning path and one vertex determine the tuple, giving \(T\le Na^9\). The lower and upper estimates then force both counts. [Disjoint fibres](Green12PuncturedStarFibres.lean) · [Spanning path](Green12LadderSpanningPath.lean) · [Coset criterion](Green12TernaryClosureProfiles.lean)

Green asks for the Cayley case of the ten-vertex Möbius ladder. Related Open Math Agents work treats tensor powers and strict additive energy. Here the support of the three-point difference distribution enters the count. [Green, problem 12](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.12) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1547) · [Tensor reduction](https://github.com/lefttosolve2/open-math-agents/pull/116782) · [Energy step](https://github.com/lefttosolve2/open-math-agents/pull/116993)

## Verification

Lean 4.33.1 rebuilt and independently kernel-replayed all 11 modules. All 55 named axiom reports matched the development objects and used only axioms among `propext`, `Classical.choice` and `Quot.sound`. The host comparison verified the pinned ordered tuple predicate, real density normalization, correction term, sharp coset criterion and difference-set hypothesis. The inventory covered 282 pinned upstream sources and 1,410 object components. Exhaustive counts on 247 nonempty cyclic subsets through order seven found 41 equality cases and 206 strictly positive remainders.
