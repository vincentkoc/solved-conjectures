# Counts of terminating Juggler starts

Let $J$ be the original map, taking $\lfloor\sqrt n\rfloor$ at even inputs and $\lfloor n^{3/2}\rfloor$ at odd inputs. Count the positive starts $n\le X$ for which some iterate $J^j(n)$ equals $1$ with $j\le T$.

* For every integer $X\ge1000$, take $T=101+\lfloor\log_2\lfloor\log_{1000}X\rfloor\rfloor$. The count is at least $10^{-6}X^{1999/2000}$. Lean proves the equivalent integer inequality $X^{1999}\le(10^6\,\mathrm{count})^{2000}$.
* For $r\ge0$, set $m=2^{2^r}$ and $X=(m+1)^m$. At least $X\log\log X/(6\log X)$ starts reach $1$ within $2^r+r+1$ iterations. These cutoffs are unbounded. This estimate uses only the even branch down to $2$.

Both statements count witnessed termination under the literal map. The conjecture that every positive start terminates remains open. [Pinned DeepMind statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/JugglerConjecture.lean) · [All cutoffs](JugglerFiniteRangeTransfer.lean.in) · [Explicit subsequence](JugglerNearLinearCohorts.lean)

## The count

The interval $[u^2,(u+1)^2)$ contains at least $u$ even predecessors of $u$. Predecessors of different integers are disjoint. After $k$ inverse steps from $m>0$, the cohort lies in $[m^{2^k},(m+1)^{2^k})$, contains at least $m^{2^k-1}$ distinct starts, and every member reaches $m$ after $k$ iterations. [Even preimages](JugglerEvenPreimages.lean) · [Iterated count](JugglerAncestorCohorts.lean)

At an arbitrary cutoff $X\ge1000$, put $k=\lfloor\log_2\lfloor\log_{1000}X\rfloor\rfloor$. The integer $2^k$-th root gives an even $997\le m<10^6$ with $(m+1)^{2^k}\le X<(m+3)^{2^k}$. Since $(m+3)^{1999}\le m^{2000}$, the cohort gives the stated power after absorbing a factor $m<10^6$. The first step from $m$ reaches a positive integer at most 1000. Ivillar’s finite kernel certificate verifies at most 100 further steps. The reduction separating this finite range was submitted by marcusbuffett. [Cutoff selection](JugglerCutoffScales.lean) · [Uniform bound](JugglerTerminatingCount.lean) · [Finite reduction](https://github.com/lefttosolve2/open-math-agents/pull/9365) · [Ivillar’s checked computation](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/13071)

For the second bound, choose $k=2^r$ so that $2^k=m$. The cohort size is at least $m^{m-1}$ and $(m+1)^m\le3m^m$. Since $\log X=m\log(m+1)$ and $\log\log X\le2\log(m+1)$, this gives the displayed count. Repeated squaring supplies the seeds, whose forward trajectories need just $r+1$ steps. Classical computations tabulate individual total stopping times. [Stopping-time data and references](https://oeis.org/A007320)

## Replay

In the pinned Lake environment run the focused notebook replay with `JugglerNearLinearCohorts`. For the unconditional all-cutoff bound, use the pinned Formal Conjectures checkout `FC`, an Open Math Agents checkout `OMA` containing the two immutable source revisions below, and the notebook root as the initial directory. The adapter also verifies the step bound for the existing boolean certificate.

```sh
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
external="$snapshot/external"
mkdir -p "$external/OMAReductions"
r=R_JugglerConjecture_juggler_conjecture_R1
git -C "$OMA" show 8e5fa48375c22e2ae23b84f96b00b94962abfe71:reductions/JugglerConjecture.juggler_conjecture.R1.lean > "$external/OMAReductions/$r.lean"
git -C "$OMA" show e4515576042a905543e7cf7e278c819fd0c952e0:proofs/JugglerConjecture.juggler_conjecture.R1.H1.lean > "$external/JugglerFiniteRangeInput.lean"
proof="$snapshot/research/wikipedia/juggler/JugglerFiniteRangeTransfer.lean"
cp "$proof.in" "$proof"
(cd "$FC" && lake build FormalConjectures.Wikipedia.JugglerConjecture && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$1:$LEAN_SRC_PATH"
  (cd "$1" && lean -R . -o "OMAReductions/$2.olean" "OMAReductions/$2.lean" &&
    lean -R . -o JugglerFiniteRangeInput.olean JugglerFiniteRangeInput.lean)
  python3 "$3/scripts/replay-research" JugglerFiniteRangeTransfer
' sh "$external" "$r" "$snapshot")
```

The independent Lean 4.33.1 replay rebuilt the canonical source, the two unmodified external inputs and the six notebook modules. All 17 embedded axiom reports and the separate compiled-inventory audit covering 39 declarations use only propositional extensionality, classical choice and quotient soundness. [Immutable finite proof](https://github.com/lefttosolve2/open-math-agents/blob/e4515576042a905543e7cf7e278c819fd0c952e0/proofs/JugglerConjecture.juggler_conjecture.R1.H1.lean)
