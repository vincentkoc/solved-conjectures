# Quadratic colour patterns and common sumset codimension

For every \(d\ge1\) and every \(n\ge\binom{d+1}{2}\), there is a partition of \(\mathbb F_2^n\) into \(2^d\) equal cells defined by \(d\) quadratic coordinates for which
\[
  \bigcap_i(A_i+A_i)
\]
is a linear space of codimension exactly \(\binom{d+1}{2}\). One cell of this same partition is a linear space of codimension \(d\). Together with the common popular flat of codimension at most \(4d^2\), this gives the order of the worst common affine codimension, including on balanced quadratic partitions. Green’s question asks for a flat in the double of some cell of an arbitrary partition. [Numbered partition](quadratic-pattern-profiles/Green53LabelledQuadraticExamples.lean) · [Common upper bound](COMMON-QUADRATIC-FIBRES.md) · [Pinned Green 53](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/53.lean)

## Balanced examples

Start with a single point. Given a map \(f:U\to V\), extend it by
\[
 (a,t,x)\longmapsto (a,f(x)+a t),\qquad a\in\mathbb F_2,\quad t\in V.
\]
In the zero half every old fibre gains a free copy of \(V\). In the one half the output fixes \(t\) once \(x\) is chosen. Thus balance is preserved. A direction \((a,b,h)\) belongs to all doubled fibres exactly when \(a=0\), \(h\) belongs to all old doubled fibres, and \(b=f(x)+f(x+h)\) for some \(x\). If the only old common direction is zero, the only new one is zero. Each step adds one output bit and as many input bits as the new output dimension. Adding free coordinates gives the assertion in every larger cube. [Exact direction test](quadratic-pattern-profiles/Green53SelectorCommonDirections.lean) · [Balanced fibres](quadratic-pattern-profiles/Green53BalancedSelectorFibres.lean) · [Padding](quadratic-pattern-profiles/Green53BalancedCommonCodimension.lean)

In matrix coordinates the map has the form \((a,B)\mapsto(I+B)a\) with \(B\) strictly triangular. The unitriangular family is classical. De Seguins Pazzis treats large affine spaces of invertible matrices. The direction test above concerns the intersection of the doubled evaluation fibres. Independent finite enumeration checked 33,620,499 ordered same-colour pairs through \(d=5\). [Matrix-space context](https://arxiv.org/abs/1102.2493)

## Simultaneous patterns

Let \(q:\mathbb F_2^n\to\mathbb F_2^d\) be quadratic with polar map \(B\). There is one linear space \(H\) of codimension at most \(3d^2\) such that the following criterion works for every family \(z_i\in H\). Write \(Lx=(B(z_i,x))_i\). The prescribed pattern \(q(x)=y,\ q(x+z_i)=v_i\) occurs exactly when \(y\) lies in the image and
\[
   (y+v_i-q(0)-q(z_i))_i\in\operatorname{im}L.
\]
Every realized pattern has at least \(2^{n-2d-\operatorname{rank}L}\) basepoints. A space of dimension at most \(3d\) supplies the shift that adjusts the base colour while preserving the polar equations. Restricting the fibre indicator to the resulting linear constraint space proves the count. [Solubility criterion](quadratic-pattern-profiles/Green53TranslatedQuadraticPatterns.lean) · [Representation count](quadratic-pattern-profiles/Green53RankWeightedPatterns.lean)

## Image size and input dimension

Modulo the translation periods of its image, \(q\) factors through at most \(3d^2\) linear coordinates. For an odd-sized image this holds for \(q\) itself. For each \(d\ge1\), there is a quadratic map whose image omits exactly one value and that requires at least \(\binom{d+1}{2}-1\) linear inputs. The extension above now starts with a constant one-bit map on a point. In degree three, the two-bit map \((t,u,v)\mapsto(t,t\langle u,v\rangle)\) has three values and requires all \(2r+1\) input bits for \(u,v\in\mathbb F_2^r\), \(r\ge1\). [Image quotient](quadratic-pattern-profiles/Green53ImageTranslationPeriods.lean) · [Odd image](quadratic-pattern-profiles/Green53OddImageFactor.lean) · [One omitted value](quadratic-pattern-profiles/Green53TriangularQuadraticMaps.lean) · [Cubic example](quadratic-pattern-profiles/Green53CubicMissingColour.lean)

The ordinary replay entry points are Green53LabelledQuadraticExamples, Green53RankWeightedPatterns, Green53OddImageFactor, Green53TriangularQuadraticMaps and Green53CubicMissingColour. The pinned comparison also checks the literal numbered partition, every cell size, the common intersection and the distinguished linear cell in the canonical cube.
