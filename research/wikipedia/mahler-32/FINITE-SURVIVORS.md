# Counting finite survivors of Mahler’s three-halves test

Let $\delta=\log(3/2)/\log 2$. For every $B\ge0$ and $X\ge1$, the set of canonical Z-numbers in $[B,B+X)$ is finite, and its cardinality is at most
$$
\frac92(1+3X/2)^\delta.
$$
Flatto proved the counting exponent $\delta$ in 1992, sharpening Mahler’s bound. The translated estimate below follows by counting finite cylinders in arbitrary blocks. The finiteness of the total set and the existence of even one Z-number remain undecided by the estimate. [Flatto](https://doi.org/10.1090/conm/135/1185087) · [Mahler](https://doi.org/10.4171/DMS/8/39) · [Flatto, Lagarias and Pollington](https://matwbn.icm.edu.pl/ksiazki/aa/aa70/aa7023.pdf)

The pinned `IsZNumber x` tests $x>0$ and $\{x(3/2)^n\}<1/2$ for every $n\ge1$. Set $y=3x/2$ to start the finite test at exponent zero. A strip $[m,m+1)$ survives depth $k$ when **some** $y$ in that strip passes all tests $0\le j\le k$. In every translated block of $2^k$ consecutive strips with nonnegative integer starting point, the number $C_k$ of surviving strips satisfies
$$
(3/2)^k\le C_k\le 3(3/2)^k-2.
$$
The lower bound counts strips with a finite witness, which may change with $k$. [Canonical declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/Mahler32.lean) · [Predicate](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjecturesForMathlib/NumberTheory/DiophantineApproximation/ZNumber.lean)

## Finite argument

Write $g_0=m$ and $g_{j+1}=\lceil 3g_j/2\rceil$. On a surviving orbit the scaled fractional part $u_j=2(y(3/2)^j-g_j)$ belongs to $[0,1)$ and evolves by $u_{j+1}=(3/2)u_j-(g_j\bmod2)$. At depth $k$ the attainable endpoints form an exact interval $[0,L)$, including the empty interval when $L=0$. Two starting integers separated by $2^k$ have the same length and opposite next parity. Their children have lengths $\min(1,3L/2)$ and $\max(0,3L/2-1)$ in some order.

The sum of lengths on each translated block doubles its number of terms and multiplies its mass by $3/2$ at the next depth. Its exact value is $(3/2)^k$. Every positive length is at most one. A parent gains an extra occupied child only when its children have total length greater than one. This gives $C_{k+1}\le C_k+(3/2)^{k+1}$ and the two bounds above. If two infinite orbits start in the same strip, their separation is at most $(2/3)^k$ for all $k$, so they coincide.

## Lean results

All declarations below belong to `Mahler32.Survivors`.

| Declaration | Scope |
| --- | --- |
| [`translated_count`, `original_type`](MahlerTranslatedCounts.lean) | Uniform translated-interval upper bound for the literal pinned predicate and definitional comparison with the conjecture. |
| [`original_block`, `initial_count`](MahlerOriginalCount.lean) | Dyadic blocks in the scaled coordinate and Flatto’s initial-interval counting exponent. |
| [`finite_sides`, `unique_in_strip`](MahlerActualStrips.lean) | Two-sided count of strips with witnesses and uniqueness for an infinite orbit. |
| [`reaches_iff`, `path_iff_fractional`](MahlerFiniteCylinders.lean) | Endpoint intervals and their equivalence to the actual fractional-part tests. |

The tracked OMA variants concern the implication from oscillation and the lower bound for oscillation. [Consequence](https://github.com/lefttosolve2/open-math-agents/pull/138) · [Oscillation](https://github.com/lefttosolve2/open-math-agents/pull/1864) · [DeepMind consequence PR](https://github.com/google-deepmind/formal-conjectures/pull/7900)

Independent kernel replay checked eight modules and 30 fully qualified axiom reports, all standard. Replay `MahlerTranslatedCounts` using the [notebook runner](../../../scripts/replay-research) in the pinned Formal Conjectures environment.
