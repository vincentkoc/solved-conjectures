# A reflection window for thin cyclic bases

Every nonempty \(k\)-element subset \(A\) of a finite abelian group of order \(q\) has a reflection \(a\mapsto s-a\) under which at most
\[
       3+\frac{2h}{k}+5(E+1)^{5/6}
\]
labels of \(A\) lack partners. Here \(h=q-|A+A|\) and \(E=k(k+1)/2-|A+A|\). Diagonal pairs count once in \(E\). The paired labels already form a reflection-invariant subset of \(A\). [Finite theorem](Green33PolynomialReflection.lean) · [Reflected subset](Green33ReflectionRigidity.lean)

For cyclic almost-bases, \(k\to\infty\), \(h=o(k^2)\) and \(E=o(k^{6/5})\) therefore give one reflection retaining \(k-o(k)\) labels. In particular, every full cyclic two-basis in the window
\[
       k-\sqrt{2q}=o(q^{1/10})
\]
has such a core. In this window the ordered additive energy is \((6+o(1))q\), and \(\sum_{t\ne0}(d_A(t)-2)^2=o(q)\) for the ordered difference counts \(d_A\). Thus almost every nonzero residue occurs exactly twice as a difference. The energy statement also holds for critical-size almost-bases with \(h=o(q)\) and \(E=o(k^{6/5})\). There is no partition or internal multiplicity hypothesis. [Excess limit](Green33ReflectionExcessLimit.lean) · [Full-basis window](Green33ReflectionPowerWindow.lean) · [Energy limit](Green33ReflectionEnergyLimit.lean)

## A consequence for undirected circulants

Let \(U=\lim_{d\to\infty}CC(d,2)/d^2\), with \(CC(d,2)\) the maximum order of an undirected circulant of exact degree \(d\) and diameter two, using the notebook's small-degree convention. If there are unbounded **odd** orders with ordinary two-bases in the displayed window, then \(U=1/2\). Equivalently, if \(U<1/2\), there is a constant \(c>0\) such that at every sufficiently large odd order **every** full two-basis has at least \(\sqrt{2q}+c q^{1/10}\) labels. The value of \(U\) remains open here. [Conditional lower bound](Green33ReflectionDichotomy.lean) · [All-degree limit](UNDIRECTED-ORDERS.md) · [Bevan–Erskine–Lewis, degree–diameter problem](https://arxiv.org/abs/1506.04962)

At odd order, choose \(c\) with \(2c=s\) and translate \(A\) by \(-c\). Adjoining the missing negatives costs at most one label for each unpaired element. Removing zero gives a connection set of degree between \(k-1\) and \(k+o(k)\). Adjoining zero for paths of length at most two restores a full two-step cover on the **same modulus**. Eventually degree plus one is smaller than the order, so the diameter is exactly two. [Finite completion](Green33ReflectionSymmetricCompletion.lean) · [Odd-order transfer](Green33ReflectionUndirectedEndpoint.lean)

## Why the exponent is \(5/6\)

Write \(r(s)\) for the ordered sum count, \(P=\max r(s)\), and \(D=1+\lfloor\sqrt{4E}\rfloor\). Distinct reflected parts intersect in at most \(D\) labels by the earlier translation inequality. For \(m\) chosen centers of total mass \(H=\sum r(s)\), Cauchy–Schwarz applied to the incidence counts gives \(H^2\le k(H+m^2D)\). This is the incidence proof behind Corrádi's intersection bound, here allowing different block sizes. [Incidence bound](Green33ReflectionIncidences.lean) · [Reflection intersections](Green33ReflectionIntersectionCap.lean) · [Jukna, *Extremal Combinatorics*, Lemma 2.1](https://web.vu.lt/mif/s.jukna/EC_Book_2nd/draft.pdf) · [Translation inequality](TRANSLATE-OVERLAP.md)

Use the high centers with \(r(s)\ge2\) and \(r(s)>k/u\), where \(u>0\). Their incidence bound gives \((k-Du^2)H\le k^2\). The polynomial \((r-1)(r-2)\) vanishes at counts one and two. Its sum is at least \((k-1)(k-2)\) by the zero difference. Holes contribute \(2h\), the low positive counts contribute at most \(2kE/u\), and the high centers contribute at most \(PH\). Combining gives
\[
       k(k-P)\le 3k+2h+\frac{2kE}{u}+kDu^2 .
\]
Putting \(u=(E+1)^{1/6}\) bounds the last two terms by \(5k(E+1)^{5/6}\). Retaining the whole polynomial moment also bounds the difference variance by \(4h+5k+8ku^5\) when \(E\le u^6,\ u\ge1,\ 6u^5\le k\). [Moment split](Green33ReflectionHighMoment.lean) · [Tradeoff](Green33ReflectionTradeoff.lean) · [Finite variance](Green33ReflectionEnergyWindow.lean)

Green asks for \(k/\sqrt q\to\sqrt2\) along unbounded cyclic orders and ordinary full sum coverage. The additive \(o(q^{1/10})\) window is a stronger assumption. The notebook's earlier exact rigidity bound retains all but \(\max(k^2-2q,0)+1\) labels in a full basis. Its two-piece energy bound uses local internal sum counts. This proof instead permits a growing additive size error and uses only the ordinary unordered excess. A Lean type comparison matched the first conclusion of **odd_window_imp** to the literal pinned **Green33.green_33** declaration. Existence at either rate remains open. [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49) · [Finite equality case](REFLECTION-RIGIDITY.md) · [Two-piece energy](TWO-PIECE-DIFFERENCE-ENERGY.md)

Enumeration of all 16,369 nonempty sets in cyclic orders 1 through 13 checked the incidence inequality and finite reflection bound. The independent Lean 4.33.1 replay of **Green33ReflectionDichotomy** covers 26 notebook modules. The 23 new axiom reports use at most **propext**, **Classical.choice** and **Quot.sound**. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
