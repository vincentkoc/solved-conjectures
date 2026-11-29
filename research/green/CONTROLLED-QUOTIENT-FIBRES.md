# Green 51. Fibre sizes in a full binary quotient

For every $m\ge3$, some $k=2^m$ points $A$ in $\mathbb F_2^{6m-4}$ have a sumset that maps linearly onto all $N=k^2/4$ points of $\mathbb F_2^{2m-2}$. The largest affine flat in $A+A$ has dimension two, and Green's guaranteed dimension at the density of $A$ is also two. Among the fibres of this single projection, the largest contains $1+2^{\lfloor(m-1)/2\rfloor}$ distinct sumset points. Exactly $k-2^{\lfloor m/2\rfloor}$ outputs have this many preimages. The projected dimension $2m-2$ is maximal for any $k$-point input in any binary ambient space. [Simultaneous witness](Green51ControlledQuotient.lean) · [Dimension bound](PRESCRIBED-QUOTIENT-IMAGES.md)

Write $F(w)=|\{z\in A+A:Pz=w\}|$. The fibre over zero contains two points. For every positive integer $h$,
$$
h^2\,|\{w:F(w)\ge1+h\}|\le k^2 .
$$
Thus the fraction of outputs with at least $1+h$ preimages is at most $4/h^2$. For these examples, the mean squared excess over one grows on the scale of $\log\log k$. With $U=\sum_w(F(w)-1)^2$ and $L=\lfloor\log_2m\rfloor$, the finite inequalities are $k^2L\le8(U-1)$ and $2(U-1)\le k^2L$. [Tail and peak count](Green51SlopeFibreStatistics.lean) · [Second-moment recursion](Green51SlopeSecondMoment.lean)

The construction begins with two labels marked zero. At a step with $s=2^a$ labels, choose a binary field $K$ of size $q=s$ or $2s$ and give each old label $i$ a different slope $c_i\in K$. Replace the mark $f(i)$ by the $q$ marks $(f(i),x,c_i x)$. Each ordered pair of distinct old labels has one lift over each of the $q^2$ new coordinate pairs. Pairs using the same old label contribute $q$ extra ordered representations precisely on the $s(q-1)$ targets $(0,u,c_i u)$ with $u\ne0$. Reading the binary digits of $m$ gives the stated sizes for every $m$. Distinct field slopes as parity-check blocks occur in the binary concatenating construction QM. [Exact lift count](Green51SlopeRepresentationLift.lean) · [Profile for every exponent](Green51SlopeProfiles.lean) · [Davydov, Marcugini, Pambianco and Wu, §3](https://arxiv.org/html/2609.16078v1#S3)

Assign the resulting marks to a compressed BCH seed and take the graph. Every unordered pair of distinct seed points gives a different point of the graph sumset. The diagonal contributes the single additional point zero. This identifies $F(w)$ with half the ordered distinct-label count, plus one at $w=0$. In related work, Konyagin and Lev use three hyperbolas from a construction of Gabidulin, Davydov and Tombak. In a binary field plane of order $q^2$ their basis has $3(q-1)$ labels and at most 18 ordered representations at every nonzero target. Here the prescribed input size is exactly $2\sqrt N$, with the Green 51 constraint on the graph. The general Green 51 density function remains open. [Marked graph](Green51MarkedSlotLift.lean) · [Fibre identity](Green51MarkedSumFibres.lean) · [Konyagin–Lev, proof of Theorem 2](https://math.haifa.ac.il/seva/Papers/ErTur.pdf) · [Canonical Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Direct XOR enumeration of the graph sumsets checked every fibre for $3\le m\le10$, plus the absence of affine three-spaces for $m=3,4,5$. At $m=10$, the 1,024 inputs give 523,777 distinct sumset points. All 262,144 outputs occur.

| Fibre size | Number of outputs |
| ---: | ---: |
| 1 | 101,407 |
| 2 | 131,073 |
| 5 | 28,672 |
| 17 | 992 |

From the pinned Formal Conjectures checkout, run

```sh
lake env python3 /path/to/solved-conjectures/scripts/replay-research Green51ControlledQuotient
```
