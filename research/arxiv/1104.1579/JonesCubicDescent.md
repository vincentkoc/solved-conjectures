# The cubic Jones coefficient occurs only at three

For every odd integer $t\ge3$ and every integer $u\ge2$, the equation
$$
3u(u^2-u+1)=2(2^t+1)
$$
holds precisely at $(t,u)=(3,2)$. In Lean, `cubic_parameter_iff` classifies the **parameter** in the notebook's existential predicate `cubicParameter`. At $t=3$ the equation becomes $u(u^2-u+1)=6$, and $u\ge3$ already gives a larger left factor product. [Parameter theorem](CunninghamJonesDescentClassification.lean.in) · [Predicate and conversion to the elliptic curve](CunninghamJonesDyadicCubicParameters.lean)

The same proof removes the rank hypothesis from both shifted-gcd-four conclusions. Write $m=2(2^t+1)/3$ and consider a reducible degree $j>0$ in Jones's family with $\gcd(j+1,\lambda(m-1))=4$ and $\gcd(j,\lambda(m))\le B$, where $\lambda$ is Carmichael's function. Such a degree exists for $B\le10$ exactly when $t=3$ and $B>0$. At any cutoff $B$, a witness with $t>(B+1)(2B-1)$ exists exactly when $t=3$ and $B=1$. Here $2B-1$ follows natural subtraction as in the predicate. Theorem `fourth_order_exceptions` gives these conclusions for all odd $t\ge3$. [Witness definition](CunninghamJonesBoundedFourth.lean) · [Earlier rank-conditional conclusions](CunninghamJonesDyadicRankExceptions.lean)

## Rational two-descent

The curve $E:y^2=x^3+6x-11$ has rational rank **one**. Its two-Selmer group has order two, and every class comes from a rational point. Cremona's entry 3672l1 already gives rank one and the generator $(2,3)$. The Lean proof uses neither database assertion. It combines the previous infinite-order and independent-point theorems with a two-descent using Michael Stoll's formalization. [Rational rank and Selmer image](CunninghamJonesDescentClassification.lean.in) · [Previous lower bound](RationalRankAndJonesCoefficients.md) · [Cremona's published record](https://github.com/JohnCremona/ecdata/blob/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/allgens/allgens.00000-09999#L22255) · [Stoll's Selmer bound](https://github.com/MichaelStollBayreuth/EllipticCurves/blob/7c476bd2eea67d7966f5f14e58da8b3f70ee59f8/EllipticCurves/SelmerGroup.lean)

In the cubic field $K=\mathbb Q(h)$, with $h^3-6h-7=0$, put $v=h+1$, $w=h+2$, $g=v^2-3v-3$. Their norms are $2,3,4$, respectively, and $vg=2$. The polynomial discriminant is $-459$. The field discriminant divides it and has the same sign, giving unit rank one and a Minkowski bound strictly below seven. Explicit generators at two and three, and the absence of a root of $X^3+6X-11$ modulo five, show that every prime ideal of norm at most six is principal. This proves class number one. [Norms and the integral generators](CunninghamJonesDescentCubic.lean.in) · [Small prime ideals](CunninghamJonesSmallIdeals.lean) · [Minkowski and the unit rank](CunninghamJonesDescentClassNumber.lean.in)

The element $-w^2+6w-4$ identifies $K$ with the unique factor field of the descent polynomial. Its polynomial discriminant is $-3^5\cdot17$. The exponent at seventeen is one, so Stoll's unramifiedness theorem leaves only the rational prime three. There is a single possible place above three, as $w$ has norm three and $w^3=3(2w^2-2w+1)$. The group of square classes unramified outside this set has order at most eight. The scalar classes of $-1$ and $3$ produce four distinct rational norm classes, leaving at most two classes in the norm kernel. The rational point $(2,3)$ is not twice a rational point. It realizes the nontrivial class. [Descent field](CunninghamJonesDescentFactors.lean.in) · [Bad places](CunninghamJonesDescentPlaces.lean.in) · [Square-class count](CunninghamJonesDescentSquareclasses.lean.in) · [Norm image](CunninghamJonesDescentNormImage.lean.in) · [Halving obstruction](CunninghamJonesCubicTwoDescent.lean)

Jones's polynomial conjecture permits arbitrary shifted gcd and unshifted order. The finite-order classification above addresses only the two stated ranges. DeepMind's two canonical declarations ask for infinitely many integer prime seeds for each positive exact length, with every earlier term prime and the next term nonprime. Both infinitude statements and the unrestricted polynomial conjecture remain open here. [Jones's Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned predicates and conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4765)

## Replay

Use an independent notebook snapshot and the pinned Formal Conjectures checkout `FC`. Set `STOLL` to an immutable copy of the [matching Stoll revision](https://github.com/MichaelStollBayreuth/EllipticCurves/tree/7c476bd2eea67d7966f5f14e58da8b3f70ee59f8). Build its `EllipticCurves.MordellWeil` and `EllipticCurves.SelmerGroup` targets under Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, or point `STOLL_OBJECTS` at an independently replayed object tree from those sources. The command below runs from the notebook root.

Both Stoll's Mordell–Weil module and DeepMind's regulator define `WeierstrassCurve.Affine.Point.naiveHeight`. The snapshot gives Stoll's identifier a distinct name. The two SHA-256 checks fix the input and output of this substitution. Each of the 18 occurrences changes together. Stoll's file, including its proofs, remains otherwise byte-identical. [Stoll's height](https://github.com/MichaelStollBayreuth/EllipticCurves/blob/7c476bd2eea67d7966f5f14e58da8b3f70ee59f8/EllipticCurves/MordellWeil.lean#L274) · [DeepMind's height](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/Regulator.lean#L62)

```sh
snapshot=$(mktemp -d)
git archive HEAD research/arxiv/1104.1579 scripts/replay-research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/1104.1579"
for f in "$topic"/CunninghamJonesDescent*.lean.in; do cp "$f" "${f%.in}"; done

python3 - "$STOLL" "$snapshot" <<'PY'
import hashlib, pathlib, re, sys
src, out = map(pathlib.Path, sys.argv[1:])
source = (src / "EllipticCurves/MordellWeil.lean").read_bytes()
assert hashlib.sha256(source).hexdigest() == "247f3df5f13a4aa83b60647c43de92b6094365306a74a18f3cfe3cf6e4bcc747"
adapted, count = re.subn(rb"\bnaiveHeight\b", b"jonesDescentNaiveHeight", source)
assert count == 18 and hashlib.sha256(adapted).hexdigest() == "a4d2adb82a6cde6a99ce6485d8e10495557cd1e1ef91f4342557a23859e4845b"
dest = out / "JonesStollCompat/MordellWeil.lean"
dest.parent.mkdir()
dest.write_bytes(adapted)
PY

(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$3:$LEAN_PATH" LEAN_SRC_PATH="$1:$2:$LEAN_SRC_PATH"
  (cd "$1" && lean -o JonesStollCompat/MordellWeil.olean JonesStollCompat/MordellWeil.lean)
  python3 "$1/scripts/replay-research" CunninghamJonesDescentClassification
' sh "$snapshot" "$STOLL" "${STOLL_OBJECTS:-$STOLL/.lake/build/lib/lean}")
```

Lean 4.33.1 independently rebuilt and kernel-replayed all 43 notebook modules and all 35 Stoll modules in the dependency closures. The name-adjusted module passed a separate kernel replay. All 280 transitive Formal Conjectures sources matched the pin. The 19 named axiom reports across the eight proof files used only `propext`, `Classical.choice` and `Quot.sound`. An independent integer search at every odd parameter from 3 through 1999 returned only $(t,u)=(3,2)$.

Codex assisted with this formalization.
