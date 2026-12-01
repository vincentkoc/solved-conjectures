# Joint splitting fields in an explicit quadratic and cubic Jones window

For an odd exponent \(t\), put \(c_t=2(2^t+1)/3\). At each shift \(0\le a\le H\), take the two polynomials \(X^2+X+c_{t+2a}\) and \(X^3+X^2+X+c_{t+2a}\). Whenever \(t\ge1024(H+1)^2\), the natural permutation action of the common Galois group on their roots is the **full direct product**. In particular, the splitting field over \(\mathbb Q\) has degree \(12^{H+1}\). For any selection of \(s\) of these polynomials, including \(b\) cubics, the degree is \(2^s3^b\). The threshold works simultaneously for every selection. [Full window and subbanks](CunninghamJonesExplicitMixedWindow.lean.in) · [Fixed cubic banks](UnconditionalCubicShifts.md)

These are unconditional field statements for the two indicated degrees. The canonical conjectures ask for infinitely many prime seeds with \(k\) successive prime terms and a composite or nonprime next term under each recurrence. The field statements supply neither infinitude assertion. [Pinned predicates and conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Jones’s paper](https://arxiv.org/abs/1104.1579)

## Proof

Write \(t=2u+1\), \(Y=24\cdot2^{H+u}\), and \(s_a=4^{H-a}\). After multiplication by \(-3\) and a nonzero integer square, the quadratic and cubic discriminants become, respectively,
\[
Y^2+180s_a,\qquad Y^4+352s_aY^2+39168s_a^2.
\]
As polynomials in \(Y^2\), these are distinct monic irreducibles over the rationals with nonzero constant terms. Any nonempty subproduct stays separable after the substitution \(Y^2\) and therefore cannot be a polynomial square. [Normalization identities](CunninghamJonesMixedSquareclasses.lean) · [Factor separation](CunninghamJonesMixedFactorSeparation.lean) · [Separability](CunninghamJonesMixedBankSeparability.lean)

Let \(P\) be such a subproduct of degree \(2m\). All its coefficients below the leading term are divisible by four. Recursive cancellation of the high coefficients constructs an integral monic \(Q\) with \(\deg(P-Q^2)<m\). A deficit of \(j\) from the leading degree gives a coefficient bound \(B^j\) with \(B\le2^{20(H+1)}\). Beyond the resulting explicit cutoff, a nonzero remainder is too small to reach a second integer square and cannot vanish at the evaluation point. The exponent threshold puts \(Y\) beyond that cutoff. Even-sized selections recover independence of the original discriminants by removing square factors, and odd-sized selections have negative discriminant product. [Integral square-gap criterion](CunninghamJonesBoundedSquareValues.lean) · [Coefficient estimates](CunninghamJonesDeficitCoefficientBounds.lean) · [Window threshold](CunninghamJonesMixedShiftCutoff.lean)

The independent discriminants supply \(2^s\) in the common degree. Cubic irreducibility and the cubic permutation criterion supply \(3^b\) in the cubic subfield. These coprime divisors give the full factorial upper bound, so the injective action on root permutations is surjective. [Factorial criterion](CunninghamJonesMixedGaloisCriterion.lean) · [Cubic criterion](CunninghamJonesCubicBankCriterion.lean) · [Elliptic descent](JonesCubicDescent.md)

An independent integer check of the two normalization identities and all 27,621 nonempty subproducts for \(0\le a\le4\) and odd \(1\le t\le53\) found one square product of original discriminants. It uses the two quadratics at \(t=1\) and shifts \(0,3\). The bound above is sufficient and has no claimed optimality.

## Replay

Follow the [cubic two-descent replay](UnconditionalCubicShifts.md#replay), including its pinned external source and height-name substitution. In the same snapshot, materialize `CunninghamJonesExplicitMixedWindow.lean.in` beside its source as `CunninghamJonesExplicitMixedWindow.lean`, then pass `CunninghamJonesExplicitMixedWindow` to the notebook replay runner. The other modules introduced here have ordinary Lean sources.

Independent Lean 4.33.1 replay rebuilt and kernel-checked 120 notebook modules. All 282 recursively resolved upstream sources matched the pin. The audited arithmetic dependencies comprised 35 Stoll modules and the Mordell–Weil module with its documented height-name substitution. The comparison checked both chain predicates, the actual rational Jones polynomials, and 90 named declarations. Of 363 axiom reports, four were axiom-free and the others used only `propext`, `Classical.choice` and `Quot.sound`.

Codex assisted with the formalization.
