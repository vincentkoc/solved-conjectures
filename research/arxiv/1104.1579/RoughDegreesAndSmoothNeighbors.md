# Jones polynomials in degrees coprime to the coefficient totient

Write $P_{m,j}(X)=m+X+\cdots+X^j$. Fix any prime bound $B$. Among all pairs $(m,j)$ with $m\ge2$ supported on primes at most $B$, $j>0$ and $\gcd(j,\varphi(m))=1$, **only finitely many give a reducible polynomial over $\mathbb Q$**. Both parameters vary. Every sufficiently large degree with no prime divisor at most $B$ therefore works for every permitted coefficient. At every sufficiently large prime base $q$, all degrees $q^e$, including $e=0$, work simultaneously. The threshold depends only on $B$. The earlier density-one theorem allowed infinitely many exceptional prime bases. [Unconditional declarations](CunninghamJonesRoughDegrees.lean.in) · [Earlier prime-base result](SmoothPrimePowerDensity.md)

## Consecutive factor constants

For $m\ge3$, if $j>0$ is coprime to $\varphi(m)$ and $P_{m,j}$ is reducible, then $m=u(u+1)$ for an integer $u\ge2$. This implication has no smoothness hypothesis. In a nontrivial monic integral factorization $P_{m,j}=AC$, both constant terms exceed one. Order them as $u=A(0)\le v=C(0)$. The complementary resultant gives

$$
\bigl((-1)^{\deg A}u\bigr)^j\equiv1\pmod v.
$$

The element raised to the $j$th power is a unit. Its order divides both $j$ and $\varphi(v)$, which divides $\varphi(m)$. Thus $u\equiv\pm1\bmod v$. Since $1<u\le v$, this forces $v=u+1$. For example, $m=6$, $j=3$ attain this necessary condition with $P_{6,3}=(X+2)(X^2-X+3)$. [Signed-resultant proof](CunninghamJonesConsecutiveConstants.lean) · [Complementary congruence](CunninghamJonesComplementaryOrders.lean) · [Constant-six classification](JonesLargeDegree.md)

## Finiteness of the exceptional pairs

Størmer's theorem bounds consecutive smooth neighbours. Write $u(u+1)=Dt^2$ with $D$ squarefree. Then $(2u+1)^2-D(2t)^2=1$. The discriminant divides the product of the primes up to $\max(B,2)$, and $2t$ has no prime divisor beyond that cutoff. For each admissible discriminant, every positive Pell solution is a power $g^n$ of a fundamental unit. Write $y_n$ for its second coordinate. [Pell reduction](CunninghamJonesSmoothNeighbors.lean) · [Lehmer, *On a problem of Størmer*](https://doi.org/10.1215/ijm/1256067456)

For each allowed prime $p$ occurring in a positive $y_h$, choose one such index $h_p$. The valuation comparison $\nu_p(y_n)\le\nu_p(ny_{h_p})$ shows that every smooth $y_n$ divides $nC$ for the fixed product $C=\prod_p y_{h_p}$. The recurrence gives $2y_n\ge n(n+1)$, so $n\le2C$. This proves finiteness for every $B$. The Erdős 889 contribution by `GearoidDC` already proves the generic Pell valuation comparison and explicitly bounds neighbours with prime cutoff seven. The replay uses that valuation proof. [Smooth Pell coordinates](CunninghamJonesPellSmoothCoordinates.lean) · [Original OMA source, lines 776–930](https://github.com/lefttosolve2/open-math-agents/blob/0a1acceb786c1fbac7753d5a989058bca5a25cfd/proofs/Erdos889.erdos_889.variants.v1_eq_1_finite.R2.H1.lean#L776-L930)

The consecutive-product condition bounds $m$ in each exceptional pair. The large-degree theorem bounds exceptional $j$ for each remaining $m$, including 2. Every prime factor of $\varphi(m)$ is at most $B$ when $m$ is $B$-smooth. This gives the uniform statement for rough degrees and then the one for prime powers. [Uniform bounds](CunninghamJonesRoughDegreeBounds.lean) · [Fixed-coefficient degree bound](JonesLargeDegree.md)

## Scope and replay

Jones's Conjecture 4.1 asks for the exact exceptional degrees of a prescribed family of constants. The classification when the degree shares a prime with the coefficient totient, and for general consecutive-product coefficients, remains open. The pinned DeepMind predicates ask for infinitely many prime seeds of an exact integer chain length under $p\mapsto2p+1$ and $p\mapsto2p-1$. Both infinitude questions remain open. [Jones, §4](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned DeepMind declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

Lean 4.33.1 rebuilt and independently kernel-replayed 15 modules, including the original OMA valuation proof. All 282 transitive Formal Conjectures sources matched the pin. All 11 new theorem audits and the imported valuation audit reported only `propext`, `Classical.choice` and `Quot.sound`. Searches of DeepMind, Open Math Agents and 15,589 Left to Solve records found the existing integer-chain reductions and the related Erdős 889 result.

The core `CunninghamJonesRoughDegreeBounds` exposes the Pell valuation comparison as a hypothesis. `CunninghamJonesRoughDegrees.lean.in` discharges it with the original proof. From the notebook root, set `FC` to the pinned Formal Conjectures checkout and run the following. The source selection checks the immutable Git blob and retains the two complete valuation namespaces. [Notebook replay](../../README.md#replay) · [Merged OMA contribution](https://github.com/lefttosolve2/open-math-agents/pull/29825)

```sh
set -e
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/1104.1579"
cp "$topic/CunninghamJonesRoughDegrees.lean.in" "$topic/CunninghamJonesRoughDegrees.lean"
curl -fsSL 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/0a1acceb786c1fbac7753d5a989058bca5a25cfd/proofs/Erdos889.erdos_889.variants.v1_eq_1_finite.R2.H1.lean' \
  -o "$snapshot/oma-source.lean"
test "$(git hash-object "$snapshot/oma-source.lean")" = d1d84c37a3cb0e687d6baf0e64582963303cfbdb
python3 - "$snapshot/oma-source.lean" "$topic/Erdos889PellValuation.lean" <<'PY'
from pathlib import Path
import hashlib, sys
lines = Path(sys.argv[1]).read_text().splitlines()
start = "namespace Erdos889.PellValuation"
i = lines.index(start)
j = lines.index("end Erdos889.PellValuation", lines.index(start, i + 1))
section = "\n".join(lines[i:j+1])
assert hashlib.sha256(section.encode()).hexdigest() == "91b0accaa791990698b9fdaf4a871992db7f6a99fc4ed57b2e45e09aa381317e"
Path(sys.argv[2]).write_text("import Mathlib\n\n/-! Pell valuation section from the exact OMA blob. -/\n" +
                            section + "\n\n#print axioms Erdos889.PellValuation.pell_factorization_y_le\n")
PY
(cd "$FC" && lake env python3 "$snapshot/scripts/replay-research" CunninghamJonesRoughDegrees)
```

Codex assisted with the formalization. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)
