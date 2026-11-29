# The prime theta sum modulo thirty-two

For an odd prime \(p\), take a primitive root \(g\bmod p\) and put \(m=(p-1)/2\). For \(0\le i<m\), let \(f_i=1\) if the least positive representative of \(g^i\bmod p\) is even, and \(f_i=0\) otherwise. Let \(h_i\) record the same property for \(g^{2i}\bmod p\). Three integer sums determine the residue of the original double floor sum:
\[
 F=\sum_{i<m} f_i,\quad B=\sum_{i<m}i f_i,\quad D=\sum_{i<m} f_i h_i,\qquad
 S(p)\equiv2m+8\{B+F(F+1)-2D\}-4mF\pmod{32}.
\]
Every primitive root gives the same residue. Each iteration updates the power \(x=g^i\bmod p\), the count \(F\), the weighted sum \(B\) and the count \(D\). Given \(g\), the tail-recursive evaluator takes exactly \(m\) iterations, two modular multiplications per iteration and a constant number of \(O(\log p)\)-bit registers. A supplied candidate root can be certified by modular powers using the prime factors of \(p-1\). [Canonical congruence and existence of a generator](ThetaHalfOrbitThirtyTwo.lean) · [Integer recurrence](ThetaHalfOrbitScan.lean) · [Tail-recursive evaluator](ThetaThirtyTwoLinearScan.lean) · [Primitive-root certificate](ThetaThirtyTwoWitnesses.lean) · [Pinned sum](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

## The remaining zero class

An odd prime at which \(S(p)=0\) must satisfy \(p=8k+1\). In that class put
\[
 J=k+B+F(F+1)-2(kF+D).
\]
Then \(32\mid S(p)\) if and only if \(4\mid J\). If \(J\equiv2\bmod4\), then \(S(p)\equiv16\bmod32\), hence \(|S(p)|\ge16\). In particular, equality to zero would force \(4\mid J\). The frequency of these alternatives and positivity at every prime remain open. [Remaining obstruction](ThetaOrbitZeroObstruction.lean) · [Earlier modulo-eight result](DIAGONAL.md) · [Earlier modulo-sixteen product test](MOD-SIXTEEN.md)

The primes 113 and 241 are both 17 modulo 32 and both sums vanish modulo 16. The modulo-32 test separates them. Lean checks both values for the pinned definition. [Exact witnesses](ThetaThirtyTwoWitnesses.lean)

| \(p\) | \(g\) | \(F\) | \(B\) | \(D\) | \(J\bmod4\) | \(S(p)\bmod32\) |
| --- | --- | --- | --- | --- | --- | --- |
| 113 | 3 | 30 | 854 | 17 | 0 | 0 |
| 241 | 7 | 54 | 3158 | 26 | 2 | 16 |

## Kernel replay

Independent Lean 4.33.1 replay checked 11 modules, including the 10 notebook sources and the pinned DeepMind source. All 29 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Proof

In the half-orbit, the odd representative of the pair \(\{\pm g^i\}\) is \((-1)^{f_i}g^i\). Multiplying two representatives introduces the sign \(c_{ij}=(-1)^{\lfloor(i+j)/m\rfloor}\). Thus \(S(p)/2\) is the sum of \(c_{ij}(1-2f_i)(1-2f_j)(1-2f_{i+j\bmod m})\). This is an exact integer identity. [Odd representative parametrization](ThetaHalfOrbitSigns.lean)

The carry signs in row \(i\) sum to \(m-2i\), while on the fiber \(i+j\equiv k\bmod m\) they sum to \(2(k+1)-m\). In a mixed quadratic term the substitution \(k=i+j\bmod m\) makes opposite off-diagonal terms cancel. For the cubic term only its parity is needed, and symmetry in \(i,j\) leaves just \(i=j\). Undoing the wrap at \(2i\ge m\) combines the two diagonal corrections into \(D\). [Carry cancellation](ThetaHalfOrbitCarry.lean) · [Finite term identities](ThetaHalfOrbitTerms.lean) · [Expansion modulo 32](ThetaHalfOrbitExpansion.lean)

Berndt, Bhat, Meyer, Xie and Zaharescu give the modulo-four congruence in Proposition 7.1. Wu and Wang evaluate a related half-interval product of quadratic residues for primes \(1\bmod8\) in their Theorem 1.2. The present calculation uses the carry signs of a cyclic half-orbit and applies directly to the canonical theta sum. Existing open work includes the Hardy-row reduction and the continued-fraction approach to growth. [Original paper](https://arxiv.org/html/2501.03234v3#S7) · [Wu–Wang](https://arxiv.org/pdf/2009.03620#page=5) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Continued-fraction reduction](https://github.com/lefttosolve2/open-math-agents/pull/21388)

Codex assisted with the derivation and Lean formalization.
