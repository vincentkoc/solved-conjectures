# Granville’s direction problem in even affine dimension

Write \(D(F,d)\) for the smallest size of a subset of \(F^d\) whose chords determine every projective direction. For every \(\varepsilon>0\), all sufficiently large odd field degrees \(2m+1\), every field \(F\) of order \(q=2^{2m+1}\) and **every even** \(d\ge2\),
\[
\sqrt{2q^{d-1}}\ \le D(F,d)\ \le (1+\varepsilon)\sqrt{2q^{d-1}}.
\]
The degree threshold depends only on \(\varepsilon\). Granville asks for the smallest direction-determining set over an arbitrary finite field in arbitrary dimension. Croot and Lev give the counting lower bound and credit Konyagin’s construction from a difference basis in one lower dimension. The theorem here attains the lower coefficient for the displayed field orders and dimensions. [Croot and Lev, §5.2](https://math.haifa.ac.il/seva/Papers/Montpr.pdf) · [coordinate-space theorem](Green33GranvilleEvenAffineSpaces.lean)

## The construction

Write \(d=2s+2\), \(Y=F^s\). Choose an ordinary binary sum basis \(S\) of \(F\times Y\times Y\). Use the graph points
\[
((x,x^2),(u,v)),\qquad (x,u,v)\in S.
\]
Given a direction \(((a,b),(u,v))\) with \(ab\ne0\), choose \(c=b/a^2\) and represent \((ca,cu,cv)\) by two elements of \(S\). In characteristic two their graph chord has first two coordinates \((ca,(ca)^2)=(ca,cb)\) and remaining coordinates \((cu,cv)\).

The exceptional directions use four additional copies of \(Y\), at coordinates \((0,0,y,0)\), \((0,0,0,y)\), \((0,1,0,y)\) and \((1,0,0,y)\). When just one of \(a,b\) is nonzero, normalize that coordinate to one. When both vanish, the first two copies supply the chord. Thus the construction costs at most \(|S|+4q^s\). [Finite construction](Green33EvenSpaceParabola.lean)

The binary dimension of the parameter space is \((2m+1)(2s+1)=2t+1\), with \(t=m+(2m+1)s\ge m\). The all-odd basis theorem gives \(|S|=(1+o(1))2^{t+1}\). The main scale \(2^{t+1}\) equals \(\sqrt{2q^{d-1}}\), and the extra four copies have relative cost \(4/2^{m+1}\), independent of \(s\). The parity theorem builds on the sparse covering-code seeds of Kohlmeyer and Kruer and Faldor’s Lean formalization. [All-odd basis theorem and source credits](ODD-BINARY-BASIS-OPTIMUM.md) · [uniform estimate](Green33EvenSpaceDirectionLimit.lean)

For the lower bound, choose one chord for each projective direction. Equality of the unordered endpoint pairs forces equality of directions, including when the endpoints are swapped. Hence \((q^d-1)/(q-1)\le\binom{|P|}{2}\). This counting proof works in arbitrary finite-field characteristic. [Unordered chord bound](Green33DistinctSecantBudget.lean)

## Comparison and checks

The final declaration uses the literal space `Fin d → F`. A direction is realized when a chord equals a nonzero scalar times the prescribed nonzero vector. The connection with Green 33 runs through ordinary sum bases of elementary abelian binary groups. Green’s pinned declaration quantifies over cyclic groups. [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

Independent finite enumeration compared all normalized nonzero vectors with the chord directions of the constructed sets in dimensions two, four and six over \(\mathbb F_2\), and dimensions two and four over \(\mathbb F_8\). The four-dimensional example over \(\mathbb F_8\) covered all 585 directions. Independent kernel replay checked all four new modules and seven named axiom reports. Thirty-two certified dependency modules supplied 135 reports. Five fresh reports accompanied the source comparisons. All axioms were among `propext`, `Classical.choice` and `Quot.sound`.
