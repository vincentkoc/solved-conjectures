# Sliding occupancy of lacunary dilates

For a fixed ratio $r>1$, every finite set $A$ of $n\ge1$ positive integers with successive elements at least a factor $r$ apart admits a dilation $\theta$ for which every half-open circle interval of length $1/n$ contains at most
\[
  4\left\lceil 1+\frac{2}{r-1}\right\rceil(\lfloor\log_2 n\rfloor+2)
\]
of the points $\theta a\bmod 1$. Consequently every exponent $c>0$ in Green 86 works uniformly on this class, with the size threshold depending on $r,c$. The unrestricted declaration remains open. Its input is a finite set of signed integers and it uses the strict inequality $\{\theta a-t\}<1/n$ for every real $t$. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/86.lean), [finite bound and exponent theorem](Green86LacunaryDilations.lean).

## An exponential tail

For each $i\in A$ suppose $1+2\sum_{j\in A,\ j>i}i/j\le L$ for a positive integer $L$. The measure of the parameters in $[0,1)$ for which some interval contains more than $4Ls$ points is at most $2n/2^s$ for every natural $s$. The finite bound follows with $s=\lfloor\log_2n\rfloor+2$. For any predetermined array $A_k$ of positive integers with $|A_k|=k+1$ and budgets $L_k$, almost every single $\theta\in[0,1)$ works for every sufficiently large row with $s=3(\lfloor\log_2(k+1)\rfloor+1)+1$. This choice makes the exceptional measures summable. [Measure bound](Green86DilationMeasureTail.lean), [one dilation for an array](Green86AlmostEveryDilation.lean).

Divide the parameter interval into $M=n\prod_{i\in A}i$ equal pieces. For a fixed one of the $n$ aligned target intervals, frequency $i$ gives disjoint blocks of width $v_i=\prod_{j\in A}j/i$ in mesh units. The number of later blocks of frequency $j$ meeting a block of width $u$ is at most $u/(n v_j)+2$. Their combined widths over all later frequencies are at most $L$ times the parent width. Expanding the product of occupancy weights by its first chosen frequency bounds the conditional sum by twice that width at weight $1/(2L)$. The inequality $(1+1/(2L))^{2L}\ge2$ gives the tail after summing over aligned target intervals. An arbitrary sliding interval meets at most two adjacent aligned intervals, including at the circle boundary. [Block count](Green86FrequencyCellCounts.lean), [moment induction](Green86OccupancyMoment.lean), [transfer to half-open intervals](Green86DilationIntervalTransfer.lean), [real parameter mesh](Green86DilationParameterMesh.lean).

## Signed translated covers

Suppose $P\subset\mathbb Z$ is covered by finitely many translates of nonempty positive sets $A_j$ with $|A_j|\le |P|$. Assume $|A_j\cap[u,2u)|\le m_j$ for every positive integer $u$. Write $W=\sum_j|A_j|$, counting overlap with multiplicity. Some $\theta\in[0,1)$ satisfies the bound $4\sum_j(1+4m_j)(\lfloor\log_2 W\rfloor+2)$ at the original scale $1/|P|$. Each translation changes the sliding interval's origin. The proof uses a common parameter for all pieces. With individual budgets and levels, the sufficient condition is $\sum_j 2|A_j|/2^{s_j}<1$. [Dyadic overlap estimate](Green86DyadicFrequencyDensity.lean), [simultaneous translated covers](Green86TranslatedFrequencyCovers.lean).

Konyagin, Ruzsa and Schlag give an unrestricted estimate that yields the pinned statement for $c>1/3$. Rudnick and Zaharescu prove metric correlation asymptotics of every fixed order for lacunary sequences. The finite bound above controls the largest occupancy, and the row-wise statement allows a different finite set at every size. The OMA reductions concern unrestricted exponent ranges and integer-power estimates. [Konyagin–Ruzsa–Schlag](https://doi.org/10.1006/jnth.1999.2420), [Rudnick–Zaharescu](https://arxiv.org/abs/math/9912103), [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1742), [exponent split](https://github.com/lefttosolve2/open-math-agents/pull/29423), [half-exponent result](https://github.com/lefttosolve2/open-math-agents/pull/35359), [integer-power reduction](https://github.com/lefttosolve2/open-math-agents/pull/137776).

## Verification

Lean 4.33.1 independently rebuilt and kernel-replayed 20 modules. All 83 named axiom reports agreed with the separate host comparison and used only the standard axioms. The comparison checked the occupancy definition and the complete conjecture type against the original source. It qualified 282 upstream sources and 1,410 object components. Small exact enumerations checked 107,014 grid dilations on 246 arrays, 828 exponential moments and 14,580 parent-block inequalities. Replay log SHA-256 is `2ad2c29ab47a7d00686d9c62264a712842eabcf830ba5e7d1af1b7cb6827c3e3`.

From the pinned Formal Conjectures Lake environment, run the notebook's replay script on both `Green86TranslatedFrequencyCovers` and `Green86AlmostEveryDilation` to include all modules.
