# Factorial deficits in a growing progression

Write \(A_p=\{j!\bmod p:1\le j<p\}\), \(D(p)=p-1-|A_p|\) and \(T(x)=\log\log x\). For every \(\varepsilon>0\) there is a \(\gamma>0\) such that every sufficiently large \(X\) has at least \(\exp(\exp(\gamma T/\log T))\) primes \(p\le X\) satisfying both conditions below, with \(T=T(X)\).

- For every positive integer \(j\) with \(j^4\le T/\log T\), the order \(2j\) divides \(p-1\).
- The number of missing nonzero factorial residues satisfies \(4T\le D(p)[\log T-\log\log T+\log16-3+\varepsilon]\).

There are also arbitrarily large primes satisfying both conditions with \(T=T(p)\). The count below \(X\) is absolute. Every counted prime lies in the same class \(1\bmod\operatorname{lcm}(2,4,\dots,2\lfloor(T/\log T)^{1/4}\rfloor)\). The pinned Erdős 478 conjecture asks for the limit of \(|A_p|/p\) over all primes, which remains open. [Cofinal and counting theorems](Erdos478FourfoldProgressionDeficit.lean) · [Pinned problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## Finite witnesses

For \(0\le s<n\) let \(E_n=\prod_{i=1}^n2^i i!\). There is a prime \(p\le 2^{(2n+4)^{18}E_n}\) with \(2j\mid p-1\) for all \(1\le j\le s\) and \(D(p)\ge n(n+1)-s(s+1)\). For each \(L\ge0\) more than \(2^L\) witnesses lie below or at \(2^{(2n+4)^{19}E_n(L+1)}\). For instance \(n=10,s=3\) forces \(p\equiv1\bmod12\) and at least 98 missing residues at the same prime. A direct finite check at \(p=277\) gives 171 distinct residues among the 276 factorials, hence 105 missing nonzero residues, with \(12\mid276\). [Prime ceiling](Erdos478MovingModulusPrimeCeiling.lean) · [Simultaneous least common multiple](Erdos478CyclotomicSliceAbundance.lean)

In slots \(j\le s\) replace the factorial gap polynomial by \(X^{2j}-1\). Its complex roots occur in \(j\) opposite pairs of norm one. They use the same reflected-pair slots and orbit bound as the original gaps. The discriminant of the full original gap product excludes primes where endpoints from surviving factorial slots could coincide. The last slot remains a factorial gap, forcing \(p>2n\). Complete splitting of \(X^{2j}-1\) therefore gives \(2j\) distinct roots of unity in \(\mathbb F_p^\times\). [Paired roots](Erdos478PairedBinomialRoots.lean) · [Multiplicative orders](Erdos478TorsionOrderCertificates.lean) · [Mixed discriminant](Erdos478SharedGapDiscriminant.lean) · [Surviving endpoints](Erdos478DivisibleWitnessPeriods.lean)

For \(s=\lfloor\sqrt n\rfloor\), the guaranteed deficit loses at most \(2n\) of the original \(n(n+1)\) endpoints. In the function \(x(\log x+c)\) this costs \(O(n\log n)\), absorbed by any fixed positive slack times the retained mass. The original leading coefficient four, second logarithmic term and exponential counting order consequently survive the congruence constraint. [Loss estimate](Erdos478SquareRootLengthBudget.lean) · [Previous coefficient-four estimate](Erdos478FourfoldFactorialDeficit.lean)

Banks, Luca, Shparlinski and Stichtenoth used roots of consecutive-product polynomials to bound factorial residues. Klurman and Munsch developed the average lower bounds for missing classes. The contribution here is the simultaneous growing congruence in the notebook's effective prime bounds. [Banks et al.](https://journals.tubitak.gov.tr/math/vol29/iss2/6/) · [Klurman and Munsch](https://doi.org/10.5802/jtnb.974)

## Replay

From the pinned Formal Conjectures Lake environment, pass `Erdos478FourfoldProgressionDeficit` to the notebook's `scripts/replay-research`. Lean 4.33.1 replayed all 70 notebook modules with 89 import edges in an isolated search path. All ten new objects matched their development copies. The two compiler inventories and named axiom audits agreed for 30 new and 15 prior declarations, with 15 typed scope checks. All new declarations use only the standard axioms. The canonical limit retains its own placeholder in the separate comparison.