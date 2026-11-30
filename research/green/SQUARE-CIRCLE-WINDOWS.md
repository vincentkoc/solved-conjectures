# Green 60. Multiplicity of sums of two squares in a root interval

Let $N\ge1$, $h\ge0$, and $X=1+\lfloor h^2/(4N)\rfloor$. For each $\beta>2/3$ there is a constant $C_\beta$ such that, uniformly in $N,h,s$ and in every set of roots $A\subseteq[N,N+h]$,
\[
\#\{(x,y)\in A^2:x\le y,\ x^2+y^2=s\}\le C_\beta X^\beta.
\]
In particular the sum $s$ may be arbitrarily large compared with the projected window $X$. Diagonal representations count once. [Uniform multiplicity theorem](Green60ShortCircleMultiplicity.lean)

For any finite set $S$ of natural squares with roots in that interval this implies
\[
|S|^2\le 2C_\beta X^\beta |S+S|.
\]
The pinned Green 60 asks for a power gain in $|S+S|$ for every finite set of squares of size at least two. The estimate here depends on the root window. [Literal square sumset bound](Green60SquareWindowExpansion.lean), [pinned Green 60](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/60.lean)

## Proof

For a fixed sum $s$, each unordered representation is determined by $u=x+y$. Its other coordinate $v=y-x$ satisfies $u^2+v^2=2s$, $0\le v\le h$, and $u\ge 2N$. Subtracting the identities for two representations gives $4N|u-u'|\le h^2$. Translating the root sums into $[0,X)$ preserves their number. [Projection](Green60CircleRootSums.lean), [normalized fibre](Green60NormalizedCircleFibre.lean)

For $p\equiv3\pmod4$, the set of first coordinates of $x^2+y^2=t$ in $\mathbb F_p$ has at most $(p+3)/2$ elements, uniformly in $t$. Of the $p$ values of $z$, discard zero and the at most two roots of $z^2=t$. Every remaining $z$ gives a forbidden first coordinate $(z+t/z)/2$, because its square minus $t$ is a nonzero square and $-1$ is a nonsquare. Each forbidden coordinate has at most two preimages. At the remaining primes the proof uses the full residue capacity $p$. [Finite-field count](Green60InertCircleCapacity.lean), [finite sieve inequality](Green60CircleLargerSieve.lean)

Gallagher's larger sieve compares the resulting capacity sum $\sum_{p\le Q}\log(p)/c(p)$ with $\log X$. In the logarithmically weighted prime mean, the number of roots of the irreducible polynomial $x^2+1$ tends to one. At each odd split prime this polynomial has two roots. Consequently the capacity sum eventually exceeds $\alpha\log Q$ for every $\alpha<3/2$. Taking a cutoff at least $X^\beta$ leaves a positive margin when $1/\beta<\alpha<3/2$. The same constant covers small windows. [Prime mass estimate](Green60ProjectedPrimeMass.lean), [Gallagher's larger sieve](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/18/0/97714/a-larger-sieve), [notebook sieve inequality](../arxiv/2211.10788/HosoyaLargerSieveInequality.lean), [notebook polynomial root mean](../erdos/478/Erdos478CoprimeRootMoments.lean)

## Related results

Garaev, Garayev and Konyagin determine the sharp short-interval threshold for squares to form a Sidon set. Gabdullin's fourth-moment estimate gives quadratic sumset growth throughout the root window $h\le N^{(\sqrt5-1)/2-\varepsilon}$. Cilleruelo and Granville study the number and geometry of lattice points on short circular arcs in arbitrary directions. Here the parameter $X$ controls the largest individual fibre for an interval of square roots along the diagonal. [Garaev–Garayev–Konyagin](https://arxiv.org/abs/2602.08807), [Gabdullin, Theorem 1.4](https://arxiv.org/abs/2205.13611), [Cilleruelo–Granville](https://dms.umontreal.ca/~andrew/PDF/closelattice.pdf)

The existing catalogue branches examine Solymosi's cube extraction and an integer-power reformulation of the unrestricted conjecture. [Cube reduction](https://github.com/lefttosolve2/open-math-agents/pull/104354), [integer-power reduction](https://github.com/lefttosolve2/open-math-agents/pull/114215), [source issue](https://github.com/google-deepmind/formal-conjectures/issues/1665)

## Verification

Lean 4.33.1 independently rebuilt and kernel-replayed all 18 modules, comprising eight new files and ten published inputs. All 115 named axiom reports matched across the development objects, independently built objects, and pinned host comparison. The 31 new reports used only axioms among `propext`, `Classical.choice` and `Quot.sound`, as did all 84 reports from the published inputs. The comparison checked the literal square predicate, cardinality threshold, real exponent and sumset of the canonical declaration, then checked both window conclusions. The qualified host graph contains 282 pinned sources and 1,410 object components. Finite checks covered 139,909 unordered pairs and 138,558 nonempty fibres. Of 753 inert-prime projections, 369 reached the residue capacity.
