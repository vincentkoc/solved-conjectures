# Multiplicities of the ternary digit 2 in powers of two

Write $D(n)$ for the number of occurrences of 2 in the full ternary expansion of $2^n$. For every $0\le c<1/3$ there is a $\delta(c)>0$ such that for every $N\ge1$ and $A\ge0$,
$$
\#\{A\le n<A+N:D(n)\le c\log_3 N\}\le 6N^{1-\delta(c)}.
$$
The starting exponent can vary arbitrarily with $N$. In particular, the exponents $n>8$ with $D(n)\le c\log_3 n$ have natural density zero. The Lean declaration `Arxiv.«2107.12475».DigitFrequency.uniform_power_saving` gives the finite bound divided by $N$. The declarations `uniform_density_one` and `original_density_one` give the limits for translated intervals and the pointwise threshold.

The pinned `Arxiv.«2107.12475».CollatzLike` asks whether 2 belongs to `Nat.digits 3 (2^n)` for **every** $n>8$. An exceptional set of density zero can still be infinite. The proof uses the very same digit list, and the pointwise question remains open. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2107.12475/CollatzLike.lean) · [Stérin and Woods](https://arxiv.org/abs/2107.12475)

## Exact finite counts

Let $D_s(n)$ count the 2s among the lowest $s$ ternary digits of $2^n$, padding on the left with zeros as needed. Fix nonnegative integers $a,t,m$ and a positive integer $u$ coprime to 3. Along the $3^m$ exponents $a+2\cdot3^t u j$ with $0\le j<3^m$, the first $t+1$ digits stay fixed. The next $m$ digits range once over every ternary word. Indeed, $4^b\equiv1\pmod{3^{t+1}}$ exactly when $3^t\mid b$. The resulting generating function is
$$
\sum_{0\le j<3^m}z^{D_{t+1+m}(a+2\cdot3^t u j)}
=z^{D_{t+1}(a)}(2+z)^m.
$$
Each freely varying digit contributes two choices other than 2 and one choice of 2. On an arbitrary interval of $2\cdot3^m$ consecutive exponents, pairing both parities replaces the fixed-digit factor by $1+z$. This is an identity over any commutative semiring. At $z=0$ it bounds the number of exponents with no 2 anywhere in their expansion by $2^m$ on such an interval.

For $0<z<1$, the inequality $D(n)\ge D_{1+m}(n)$ bounds the number with $D(n)\le h$ by $(1+z)(2+z)^m/z^h$. If $c<1/3$, the derivative of $z^c$ at 1 gives a $z<1$ for which $\rho=(2+z)/(3z^c)<1$. Choose $m=\lfloor\log_3N\rfloor+1$ and $h=\lfloor c\log_3N\rfloor$. The full-period count gives the stated bound with $\delta=-\log_3\rho>0$.

## Prior results and scope

Dupuy and Weirich proved averaged equidistribution for the lowest digits of prime powers in a different prime base. Their Theorem 3 averages the proportion over the power residues in a complete period, then lets the number of digits grow. Here the full generating function in base three bounds the exceptional proportion in each translated interval. [Dupuy and Weirich](https://www.sciencedirect.com/science/article/pii/S0022314X15002139) · [Li and Zhao, §1.1](https://arxiv.org/html/2601.12753v1)

The complete-period argument for trailing ternary digits is classical. Lagarias attributes the $O(N^{\log_3 2})$ omission bound to Narkiewicz. Saye studies prescribed trailing digits and computational verification. Yu’s Theorem 1.3 gives a **smaller exponent for omission** on every translated interval. Thaler also gives a sharper omission bound with a Lean project on a different toolchain. The result here formalizes growing positive multiplicity thresholds on the pinned predicate. It makes no claim of a new number-theoretic method. [Lagarias](https://arxiv.org/abs/math/0512006) · [Saye](https://cs.uwaterloo.ca/journals/JIS/VOL25/Saye/saye3.pdf) · [Yu](https://arxiv.org/html/2611.35742v1) · [Thaler](https://doi.org/10.5281/zenodo.24130045)

The OMA reductions linked below concern fixed residue restrictions on possible exceptions. They provide context for the canonical question. The present proof imports its original Formal Conjectures source and uses classical modular lifting and digit counting. [OMA reduction 9381](https://github.com/lefttosolve2/open-math-agents/pull/9381) · [OMA reduction 120452](https://github.com/lefttosolve2/open-math-agents/pull/120452)

## Replay

From the notebook root with `FC` set to the pinned project, run

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" TernaryDigitDensity)
```

The independent build used Lean 4.33.1 and the canonical Formal Conjectures source at `f606af160664c5a10952e9a957b100a1cd45bbeb`. It replayed the pinned module and all five notebook modules in the kernel. The 21 fully qualified axiom reports used only `propext`, `Classical.choice` and `Quot.sound`.
