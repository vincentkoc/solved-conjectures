# An induced abelian Cayley subgraph in a graph of diameter two

Let a finite simple graph have diameter two, order $N$ and maximum degree at most $d$. Suppose a set of $u$ vertices induces a Cayley graph of a finite abelian group. Put $D=d+1$, $\pi=u/N$ and $\delta=D^2-N$. Then
```math
\pi D\le 1+(1+\sqrt2-\pi)\sqrt\delta.
```

If $m\ge1$ and $u\ge N/m$, the order consequently satisfies
```math
N\le D^2-\left(\frac{\max(0,D-m)}{(1+\sqrt2)m-1}\right)^2.
```

For example, if an induced abelian Cayley graph occupies at least half the vertices, the leading coefficient in this upper bound is $1-(1+2\sqrt2)^{-2}$, about $0.932$. The ambient graph can be irregular, with arbitrary edges between the subgraph and its complement and arbitrary edges in the complement. In a sequence with $N\to\infty$ and $d/\sqrt N\to1$, the proportion of vertices in any such induced subgraph tends to zero.

## Walk counts

Give each ordinary edge weight one and each diagonal entry the holding weight $D-\deg(x)$. The resulting symmetric matrix $W$ has row sum $D$. Diameter two ensures that $W^2-J$ is entrywise nonnegative, where $J$ is the all-ones matrix. Its row sum is $\delta$. The inequality $2ab\le a^2+b^2$ implies $\|Wv\|_2^2\le\delta\|v\|_2^2$ on vectors of mean zero. Taking $v$ to be the centered indicator of the induced subgraph gives $\pi D\le a+(1-\pi)\sqrt\delta$, where $a$ is the average padded degree inside the subgraph.

Let $t$ be the number of closed neighbors of a vertex in the Cayley graph. Then $t\le a$. Every internally reachable two-step endpoint is determined by an unordered pair from the closed generator set, with repetitions allowed. There are at most $t(t+1)/2$ such endpoints from each starting point. The row surplus above one in the ambient two-step walk count has total $\delta$. Summing the internal counts and applying Cauchy–Schwarz gives $a^2\le\delta+t(t+1)/2$. These two inequalities imply the displayed bound. The Lean hypothesis on the embedding is an equivalence: inside the image, equality or adjacency corresponds exactly to a group difference in the closed generator set.

## Relation to Erdős 133 and earlier bounds

The pinned minimum $f(n)$ ranges over triangle-free graphs on $\mathrm{Fin}\,n$ of diameter two, with a pointwise upper bound on every degree. The finite and asymptotic induced-subgraph bounds hold for all diameter-two graphs. The final comparison takes the literal conjectured asymptotic $f(n)\sim\sqrt n$ as an input and proves vanishing density along any growing sequence of orders and any choice of minimizers. Korsky's 2026 construction supplies the separate unrestricted asymptotic upper bound. The accepted OMA parent combines the upper and lower directions. [Pinned definition and theorem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/133.lean) · [Korsky construction as formalized by sobrien032](https://github.com/lefttosolve2/open-math-agents/pull/9377) · [OMA parent and proof credits](https://github.com/lefttosolve2/open-math-agents/pull/20234)

Šiagiová proved the same leading coefficient for diameter-two abelian lifts of regular dipoles, with a sharper finite correction for those lifts. The symmetric $m$-pole results of Jánoš and Šiagiová also have the corresponding leading coefficients. The hypothesis here requires just one induced Cayley subgraph of the stated size. It permits unequal external degrees on vertices of that subgraph. Optimality of the coefficient for this broader class is unresolved here. [Šiagiová, *diameter-two dipole bound*](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/AMUC/_vol-71/_no_2/_siagova/siagova.pdf) · [Jánoš, §3, Theorem 3.1](https://www.svf.stuba.sk/dokumenty/docs/autoreferaty/2020-21/janos.pdf)

## Verification

The independent Lean 4.33.1 run rebuilt and replayed eight modules and checked all 38 named axiom reports. Each report used only axioms among `propext`, `Classical.choice` and `Quot.sound`. The host comparison checked the literal minimum, asymptotic theorem type, finite order bound and limiting assertion for minimizing witnesses. Enumeration of all 11,318 labeled diameter-two graphs on three through six vertices checked the centered cut inequality for 699,922 nonempty cuts. The finite bounds also passed for 306,858 cyclic and 22,683 Klein-four embeddings in the tested vertex orders. The same subset can contribute to both counts.

From the notebook root set `runner="$PWD/scripts/replay-research"` and run `(cd "$FC" && lake env python3 "$runner" Erdos133ExtremalOrbitDensity)`.
