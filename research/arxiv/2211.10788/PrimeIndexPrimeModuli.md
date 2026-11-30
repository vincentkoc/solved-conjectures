# Prime-index Lucas–Fibonacci values tested only at prime moduli

Write \(U_n=2F_n+F_{n+2}=F_n+L_{n+1}\). Fix a natural number \(y\), a lower index cutoff \(K\) and any finite set \(T\) of primes to omit. For every prime \(p\notin T\), some prime \(n>K\) satisfies \(U_n\equiv y\bmod p\) if and only if one of the following holds.

- \(y=U_q\) for some prime \(q>K\).
- \(y=3\) or \(y=4\).

If the representing prime index must be arbitrarily large for each \(p\), precisely 3 and 4 survive. For prime candidates with no index cutoff, 3 is the only survivor outside the actual prime-indexed range. It is \(U_{-1}\); the other limit is \(U_1=4\). The earlier prime-index characterization used all moduli coprime to a fixed integer. The present tests may discard every composite modulus as well. [Cutoff and cofinal theorems](LucasFibonacciPrimeIndexPrimeModuli.lean) · [All-moduli antecedent](LucasFibonacciPrimeIndexClosure.lean)

## Reading an odd index

For any odd prime power \(q^k\) there are arbitrarily large primes \(p\) such that, for **all** positive odd \(i,j\), \(U_i\equiv U_j\bmod p\) forces \(i\equiv j\bmod q^k\). Set \(n=q^{k+8}\) and \(D=55q^kn\). Primes with \(D\mid p-1\) have Mertens mean \(1/\varphi(D)\). The subclasses with \(4D\mid p-1\) or \(n\) dividing the Fibonacci coindex have respective means \(1/(2\varphi(D))\) and \(1/(n\varphi(n))\). The latter is strictly smaller than \(1/(2\varphi(D))\). Removing both leaves unbounded primes; the argument uses this strict inequality without assuming independence. On those primes 5 is a square and 11 a nonsquare. The Fibonacci rank divides \(p-1\) and contains \(q^k\). [Rank witnesses](HosoyaPrimeRankWitness.lean) · [Odd coindex law](HosoyaOddJointRootLaw.lean) · [Cyclotomic mean](HosoyaCyclotomicProgressionMean.lean)

Let \(a,b\) be the roots of \(X^2-X-1\) in the prime field. The odd-index Binet identity shows that equal values give \(a^i=a^j\) or \((3+a)a^{i+j}=3+b\). The second equality would make \(11=(3+a)(3+b)\) a square, since \(i+j\) is even. The first, together with the equation with \(a,b\) interchanged, forces the rank to divide \(i-j\). Periodicity carries this test to signed odd indices. [Split-prime collision argument](HosoyaOddIndexPrimeSeparation.lean) · [Signed divisor confinement](HosoyaPrimeModulusIndexReading.lean)

The previous cofinite prime-modulus closure first recovers an upper value or a positive odd lower value. For an even upper value \(y\ne5\), \(5y^2+44\) is square, and the opposite discriminant \(5y^2-44\) is a nonsquare modulo infinitely many primes. These primes exclude every odd-index hit. The exception \(5\) equals \(U_{-3}\). Thus cofinite odd-index hits give a signed odd representative \(w\). If \(|w|>1\), choose an odd prime \(q\mid w\); one large prime modulus forces any prime representing index to equal \(q\). Taking that modulus larger than \(y,U_q\) turns the hit into equality. [Odd representative](HosoyaSignedOddPrimeTests.lean) · [Previous unrestricted-index closure](LucasFibonacciCofinitePrimeTests.lean)

## The candidate 31

The least prime modulus excluding 31 at every prime index is 71. Modulo 71 the sequence has period 70 and hits 31 only at index 63 modulo 70. Such an index is divisible by 7, and \(U_7\not\equiv31\bmod71\). Every smaller prime modulus admits a certified prime index, the largest witness in the finite table being 157. An independent full-period calculation for the 239 primes below 1,500 left exactly \(3,4\) as cofinal candidates through 400 and \(3,4,5,9,23,60\) with unrestricted prime indices. [Minimum prime test](HosoyaLeastPrimeTestThirtyOne.lean)

The pinned DeepMind conjecture asks whether the set of primes equal to an upper value at some natural index is infinite. The modular recognition theorem leaves that infinitude open. [Canonical predicate and statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Source paper](https://arxiv.org/abs/2211.10788)

Lean 4.33.1 rebuilt and independently kernel-replayed 109 notebook modules, including the least-prime certificate. All 366 axiom reports, covering 45 named declarations, used at most `propext`, `Classical.choice` and `Quot.sound`. One report was axiom-free. All 282 compiler-resolved Formal Conjectures sources matched the pinned Git blobs, including the top-level imports.

The live DeepMind declaration matched its pinned blob. Searches of open and closed DeepMind and Open Math Agents issues and PRs and 27,147 Left to Solve records found no matching prime-index classification using only prime moduli. The previous notebook results allow all indices when testing prime moduli. [DeepMind source PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Previous cofinite-prime theorem](https://github.com/vincentkoc/solved-conjectures/pull/333)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaLeastPrimeTestThirtyOne)
~~~

Codex assisted with the formalization.
