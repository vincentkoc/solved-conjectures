# A smaller error term for generalized Sidon sets in prime planes

For every $\varepsilon>0$, all sufficiently large $k$ have the following property. For every sufficiently large prime $p$ depending on $k$, there is a set $A\subset\mathbb F_p^2$ of exactly $k(p-1)+1$ points satisfying
$$
\max_z \#\{(a,b)\in A^2:a+b=z\}\ \le\ k^2+\varepsilon k^{3/2}.
$$
Cilleruelo, Ruzsa and Vinuesa’s Theorem 3.1 gives the same cardinality with cap $\lfloor k^2+2k^{3/2}\rfloor$. The theorem above improves the order of the excess in this comparison. It counts ordered pairs, including diagonal pairs. [All-$k$ theorem](Green35SidonSubleadingPlanes.lean) · [Cilleruelo–Ruzsa–Vinuesa, Theorem 3.1](https://arxiv.org/pdf/0909.5024#page=7)

## The finite bounds

* If $k=16^d$, the cap is at most $k^2+62^d$. The error divided by $k^{3/2}$ is exactly $(31/32)^d$ for this bound.
* If $0<k\le16^d$, the cap is at most $k^2+8\cdot62^d$. Taking $d=\lfloor\log_{16}k\rfloor+1$ bounds the excess by $496\,k^{\log_{16}62}$, with exponent $1.48855\ldots$. Lean proves the finite prefix estimate and its little-o consequence. [Full digit blocks](Green35SidonPlantedParabolas.lean) · [Prefixes](Green35SidonSubleadingPlanes.lean)

## Construction

Take the union of the parabolas $(x,x^2/u)$ for $k$ consecutive nonzero slopes $u=t+i$. Distinct parabolas share just the origin. Write $\chi$ for the quadratic character with $\chi(0)=0$. If $u+v\ne0$, the number of ordered pairs from labelled parabolas $u,v$ over $(a,b)$ is exactly
$$
1+\chi(u)\chi(v)\chi\big((u+v)b-a^2\big).
$$
Completing the square proves the identity, including the case of zero discriminant. Counting labelled pairs gives an upper bound for the actual Cartesian-product fibre. The shift $t$ excludes all opposite slopes, including $u=v=0$. [Pair count, finite set size and Cartesian-product comparison](Green35SidonParabolaFibres.lean)

Prescribe $\chi(t+i)=e_i$ for a chosen sign sequence. Peralta proves a quantitative distribution estimate for such patterns at arbitrary distinct shifts. The Lean proof derives the needed existence statement from the notebook’s elementary Stepanov bound. It expands the pattern indicator into products of characters. Every nonempty product comes from a polynomial with a simple root, so its complete sum is uniformly $o(p)$ at bounded degree. The argument permits any bounded list of forbidden shifts. [Peralta, 1992](https://cr.yp.to/bib/1992/peralta.pdf) · [Character cancellation](Green35SidonSimpleRootCancellation.lean) · [Pattern realization](Green35SidonLegendrePatterns.lean) · [Stepanov auxiliary polynomial](Green33FiniteQuarticCharacter.lean)

The error is controlled by $\sum_{i,j}e_i e_j f(i+j)$ for tests $|f|\le1$. Use a length-16 sign sequence negative at zero-based positions $2,4,5,7,11,15$ and positive elsewhere. The sum of the absolute coefficients of its polynomial square is 62. Repeating the digits multiplies this bound, even when different digit sums produce the same integer. A prefix has at most one incomplete block per digit level. Keeping separate estimates for one incomplete side and two incomplete sides gives factors six and eight. [Seed and product estimates](Green35SidonSignedDigits.lean) · [Prefix argument](Green35SidonDigitPrefixes.lean)

## Scope and checks

An independent enumeration at $p=1031,t=107$ found 16,481 points and peak 304, below the certified cap 318 for this sign pattern. It counted actual point pairs at first coordinates zero and one. Scaling by $(x,y)\mapsto(cx,c^2y)$ for $c\ne0$ accounts for all 1,062,961 targets.

The ambient group is the additive prime plane. Pinned Green 33 asks for cyclic two-bases of asymptotically optimal size. Green 35 concerns a continuous autoconvolution constant, and Erdős 158 concerns infinite subsets of the natural numbers with an unordered cap. These questions remain open. Live issue and PR searches in DeepMind and Open Math Agents, the Left to Solve index, and a literature search for generalized Sidon sets and parabola constructions located the published prime-plane comparison above. Codex assisted with formalization. [Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean) · [Green 35](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/35.lean) · [Erdős 158](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/158.lean)

From the notebook with the compatible Lean 4.33.1 checkout in `FC`, replay the root and its dependencies. Seven new modules print 18 theorem axiom reports.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" Green35SidonSubleadingPlanes)
```
