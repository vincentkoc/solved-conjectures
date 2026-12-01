# Divisor support at sums of two square indices

Put \(U_n=2F_n+F_{n+2}\). For all \(m>0\) and \(r,d\ge0\) there is an exact finite test for
\[
    m\mid U_{r+d(x^2+y^2)}\quad\text{for some }x,y\ge0.
\]
Let \(e\) be the least positive \(k\) with \(m\mid F_{dk}\). Then \(1\le e\le m^2\). Search \(0\le s<e\) for \(m\mid U_{r+ds}\). If no such \(s\) exists, the test fails. Otherwise this \(s\) is unique. Put \(g=\gcd(s,e)\), \(u=s/g\), \(v=e/g\), and let \(K\) be the product of primes congruent to \(3\bmod4\) whose exponent in \(g\) is odd. The test succeeds exactly when
\[
    \gcd(K,v)=1,\qquad u\equiv K\pmod{\gcd(v,4)} .
\]
This includes \(m=1\), nonprime \(m\), zero offset, and the constant progression. The prime-values conjecture asks whether infinitely many *whole terms* \(U_n\) are prime and remains open. [Divisor criterion](HosoyaSquareSumIndexSupport.lean) · [Executable residue predicate](HosoyaInertSquarefreeCarrier.lean) · [Pinned prime-values declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

## One prime progression for each positive test

With \(C=gK\), one has \(C\mid g^2\), and \(C\) is a sum of two squares. There is a reduced residue \(z\bmod 4v\) such that **every prime \(p\equiv z\bmod 4v\)** is \(1\bmod4\), \(Cp\) is a sum of two squares and \(m\mid U_{r+dCp}\). Dirichlet's theorem gives arbitrarily large such primes. For the unshifted sequence, 3 divides \(U_3\) and 19 divides \(U_{12}\). Their respective classes \(3\bmod4\) and \(12\bmod18\) contain no sums of two squares. In contrast, 5 divides \(U_{1^2+1^2}\), and no square index gives a multiple of 5. [Fixed progression and strict examples](HosoyaSquareSumPrimeClasses.lean) · [Split-prime construction](HosoyaSplitNormPrimeClasses.lean)

The Fibonacci step rank comes from the invertible recurrence on pairs modulo \(m\). The notebook's divisor-phase theorem puts every hit in the residue class of any one hit. For the norm test, take a positive representative \(gw\) in that class, and let \(h=\gcd(g,w)\). At each prime \(3\bmod4\) the exponent in \(gw\) is even. It follows that \(gh\) and \(w/h\) are sums of two squares, and \(h\) contains \(K\). The represented unit \(w/h\) has residue \(1\bmod\gcd(v,4)\). Replacing \(h\) by \(K\) preserves the residual condition since \(h/K\) is also represented. For the converse, combine the classes \(p\equiv1\bmod4\) and \(Kp\equiv u\bmod v\), then multiply representations of \(C\) and \(p\). Representation in residue rings is classical. Burns treats local representation counts in prime-power residue rings. [Content argument](HosoyaSquareSumContent.lean) · [Phase theorem](HosoyaPrimeParameterClasses.lean) · [Burns](https://arxiv.org/abs/2004.10269)

## Verification

Direct enumeration of square residues checked all 125,250 residues at moduli 1 through 500, including the reduced prime class for each of the 111,487 represented residues. Direct Fibonacci recurrence checks compared 9,720 divisor, offset and step triples with the finite test. The pinned and live canonical source blobs agreed. The DeepMind, Left to Solve, Open Math Agents and personal notebook searches covered the arXiv problem, this binary form and integer divisor support. The earlier one-variable polynomial-index results address a different input set. [Source issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Canonical formalization](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

Lean 4.33.1 rebuilt and independently kernel-replayed all 10 notebook modules. The 282 recursively resolved Formal Conjectures sources matched the pin. The 73 axiom reports covered 36 named comparisons. One report was axiom-free and all others used only `propext`, `Classical.choice`, and `Quot.sound`.

From the pinned Formal Conjectures Lake environment, pass `HosoyaSquareSumPrimeClasses` to the [focused notebook replay](../../README.md#replay).

Codex assisted with the formalization.
