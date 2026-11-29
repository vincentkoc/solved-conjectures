# Cheaper lifts for incomplete cyclic two-bases

Let \(A\subseteq\mathbb Z/M\mathbb Z\) be nonempty, let \(k=|A|\), and let \(e\ge1\) count the residues missing from sums of **distinct** seed elements. Then ordinary cyclic two-bases exist at infinitely many exact moduli \(MQ^2\) with size at most
\[
(k-1+2\sqrt e)Q+ks+e+1,\qquad s=k!M,\quad Q=s\ell+1 .
\]
In particular \(M\le S(k-1+2\sqrt e)^2\), where \(S\) is the common limiting maximal cyclic order divided by the squared size budget. The previous finite certificate charged \(k+2\sqrt e\). The improvement saves one full unit in the coefficient of \(Q\) for every nonempty seed with a missing strict sum. At \(e=0\) the existing strict seed lift costs \(kQ+O_A(1)\). [Optimized lifts and certificate](Green33AnchoredRepairCost.lean) · [Earlier repair](APPROXIMATE-COVERS.md) · [Order constant](MAXIMAL-ORDERS.md)

## Sharing an existing progression

Use the rectangular lift in \(\mathbb Z/Q^2\mathbb Z\times\mathbb Z/M\mathbb Z\). The progression at the seed's \(i\)-th label has step \(w_i=s+iQ\) and length \(s+Q\). Two different seed labels cover the entire fiber over their sum. Each step is a unit modulo \(Q^2\), since \(Q\) is coprime to \(s\). The choice of \(Q\) also makes this product cyclic. Bevan, Erskine and Lewis give the degree–diameter product-construction setting. The notebook's distinct-pair progression lemma and its earlier radix repair are the inputs here. [Bevan–Erskine–Lewis](https://arxiv.org/abs/1506.04962) · [Progression-pair lemma](Green33StrictCoverLift.lean) · [Earlier finite certificate](Green33ApproximateCovers.lean)

Choose one seed label \(a\) and take \(d=\lfloor Q\sqrt e\rfloor+1\). Lengthening its arm to \(s+d\) uses only \(d-Q\) extra slots. For each missing residue \(z\), place multiples of \(dw_a\) at label \(z-a\). Express \(w_a^{-1}x\) by its least residue and divide it by \(d\). The remainder lies in the long arm and the quotient indexes the short progression. This represents every \((x,z)\). The exact integer cost is at most
\[
k(s+Q)+(d-Q)+e(\lfloor Q^2/d\rfloor+1).
\]
Taking the floor in \(d\) gives the stated bound including its end terms. [Finite lift](Green33SingleAnchorLift.lean) · [Width optimization](Green33OptimizedRadixCost.lean)

## Weighted repairs

Choose an extra label set \(L\), integers \(b_a\ge1\) at the seed labels and integers \(d_u\ge1\) at the extra labels. Suppose every missing residue \(z\) has a representation \(z=a+u\) with \(a\in A,\ u\in L,\ d_u\le b_a\). There is a full ordinary cyclic basis at every modulus \(MQ^2\) above, with size at most
\[
ks + Q\sum_{a\in A} b_a+\sum_{u\in L}(\lfloor Q/d_u\rfloor+1).
\]
Consequently \(M\le S(\sum b_a+\sum 1/d_u)^2\). The long arm at \(a\) has length \(s+b_aQ\). For each \(u\), the stride \(sd_uQ\) of its short progression works with every eligible arm because \(d_uQw_i\equiv sd_uQ\bmod Q^2\). This permits one short progression to supply several missing layers. The seed and extra label sets can overlap. [Common stride](Green33AnchoredRadixPairs.lean) · [Weighted square-fiber lift](Green33SharedRadixLift.lean) · [Weighted certificate](Green33WeightedRepairCertificate.lean)

For example, modulo 15 take \(A=\{0,1,2\}\), both labels 0 and 1 of width two, and label 2 of width one. Put \(L=\{4,6,8,10,12,14\}\) with radix two at each label. The three strict sums are \(1,2,3\). The translates \(L\) and \(1+L\) cover all twelve other residues. The coefficient of \(Q\) in the weighted bound is \(8\), compared with \(2+2\sqrt{12}\) from the single-arm bound for this seed. This example illustrates sharing. The notebook's unconditional constructive coefficient across all cyclic seeds is \(18/\sqrt{130}\). [Eighteen-label seed](QUARTIC-SEED.md)

## Scope and verification

The input uses distinct seed pairs, and the constructed basis allows equal summands, as in the pinned Green 33 declaration. The repair changes the modulus. The exact lifting theorem and the order-constant comparison do not establish the existence of a new seed reaching \(\sqrt2\). [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean) · [Statement discussion](https://github.com/google-deepmind/formal-conjectures/issues/1589)

The focused Lean 4.33.1 replay starts at **Green33WeightedRepairCertificate**, with 13 notebook modules and 18 named axiom reports across the nine new sources. Direct enumeration checked 251,124 single-arm radix decompositions and 209,270 common-stride decompositions, including widths that do not divide the kernel order.
