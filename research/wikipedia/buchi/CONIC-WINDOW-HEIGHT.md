# Height of the shift in an integer Büchi run

If $(x+n)^2+a$ is a square for $0\le n<M$, then for every sufficiently large $M$ either $a=0$ or
$$
|a|\ \ge\ \exp\!\left(\frac{M\sqrt M}{3840}\right).
$$
The onset is independent of both integers $x$ and $a$. The negation of the pinned Büchi conjecture is equivalent to the existence, at every sufficiently large length, of runs meeting this lower bound. Existence of a universal length forcing $a=0$ remains open in the pinned catalog. [Original height alternative and equivalence](BuchiIntegerShiftHeight.lean) · [DeepMind statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/Buchi.lean)

## The finite obstruction

For an odd prime $p\nmid a$ and $4\le H\le p$ with $2H\le M+1$, the integer run forces $H^3\le96p^2$. Consequently, for any $Y$ with $96Y^2<H^3$ and $H\ge4$, $2H\le M+1$, the primorial up to $Y$ divides the primorial up to $96$ times $|a|$. Every prime in $(96,Y]$ divides the shift. For $a\ne0$ this gives the finite inequality $\log |a|\ge\vartheta(Y)-\vartheta(96)$. [Cubic bound](BuchiIntegerCubicBound.lean) · [Prime and primorial divisibility](BuchiPrimorialShift.lean)

Over $\mathbb F_p$, write $u=y-z$ on the conic $y^2=z^2+a$. Its first coordinate is $z=(a/u-u)/2$. Every represented $z$ has at least two points above it except at the at most two roots of $z^2=-a$. For $I=\{0,\ldots,H-1\}$ and $t=x+H-1$, each $t+i-j$ is represented. Counting all such pairs with their conic multiplicities gives an incidence count $C\ge2H^2-2H$. [Conic coordinates](BuchiConicParametrization.lean) · [Transfer of the integer squares](BuchiIntegerConicRun.lean) · [Branch counts](BuchiConicBranchCounts.lean)

The Fourier transform of $I-I$ counted with multiplicities supplies the nonnegative weights $|\widehat{1_I}(k)|^2$, of total mass $pH$ and maximum at most $H^2$. The fourth moment of the conic spectrum away from zero is at most $6p^3$, by square-frequency sampling of the notebook’s Kloosterman moment. Two Cauchy–Schwarz inequalities give $(pC-(p-1)H^2)^4\le6p^6H^5$. Combining this with the incidence lower bound yields the cubic obstruction. Choosing $K=\lfloor\sqrt{\lfloor M/2\rfloor}\rfloor$, $H=K^2$ and $Y=\lfloor K^3/10\rfloor$, the Chebyshev lower bound yields the stated height. [Conic fourth moment](BuchiConicFourierMoment.lean) · [Weighted discrepancy](BuchiConicDiscrepancy.lean) · [Chebyshev estimate](BuchiChebyshevHeight.lean)

## Prior results and replay

Sáez, Vidaux and Vsemirnov studied optimal modular Büchi lengths and give stronger asymptotic modular estimates using character sums. Their sequel treats arbitrary quadratics over prime-power rings. The contribution here is an elementary fourth-moment formalization with explicit constants, primorial divisibility and direct transfer to DeepMind’s integer predicate. Xiao’s claimed resolution is discussed in the separate upstream issue. [Sáez–Vidaux–Vsemirnov](https://doi.org/10.1016/j.jnt.2014.10.008) · [Prime-power sequel](https://arxiv.org/abs/1905.01411) · [DeepMind discussion](https://github.com/google-deepmind/formal-conjectures/issues/5602)

Run the notebook’s `scripts/replay-research` with `BuchiIntegerShiftHeight` from the pinned Lake environment. Independent Lean 4.33.1 replay rebuilt two pinned canonical sources, eight signed theta modules and twelve Büchi modules. All 86 embedded reports and the separate audit of 34 named declarations use only propositional extensionality, classical choice and quotient soundness.
