# Counting decimal inputs after two digit products

Let $D(n)$ be the product of the decimal digits of $n$, with $D(0)=0$. For $d\ge1$, let $E_d$ count the integers $10^{d-1}\le n<10^d$ with $D(D(n))\ne0$. Then
$$
E_d=o(8^d).
$$
Exactly $9^d$ inputs survive the first step. Thus the number that first reach zero on step two is $9^d-E_d$. Every $d$-digit exception to the pinned eleven-step conjecture belongs to $E_d$. This leaves open whether such an exception exists. [Pinned digit product and conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2110.04263/MultiplicativePersistence.lean)

There is a finite estimate. For each integer $m\ge0$, put $K=25^m$ and $L=2(2m+1)+K$. The original input count satisfies
$$
\frac{E_d}{8^d}\le
 (5/8)^d+5(9/10)^m+2(9/25)^m+
 (1-K/8^L)^{\lfloor d/L\rfloor}.
$$
For fixed $m$ the last term tends to zero as $d\to\infty$. Then $m$ can be taken arbitrarily large. The block length grows exponentially in $m$.

## Counting by blocks of input digits

An input containing zero vanishes at the first step. If its digits include both $5$ and an even digit, its first product is divisible by ten and the second vanishes. Only $5^d$ words use exclusively odd digits. It remains to count words on the eight digits $1,2,3,4,6,7,8,9$. Every product on that alphabet is coprime to five. The order of the input digits contributes its full multiplicity to the count.

Set $t=2m+1$. The lifting-the-exponent lemma gives $6^h\equiv1\pmod{5^t}$ exactly when $5^{t-1}\mid h$. Among the $8^L$ blocks of length $L$, designate $K=5^{t-1}$ particular words, one for each $0\le j<K$. The first $2t+j$ digits in the word are sixes and the rest are ones. For any fixed product $a$ of the other digits, $a6^{2t+j}$ visits $K$ distinct residues modulo $5^t$, hence also modulo $10^t$. Each residue is divisible by $2^t$, and the full product is at least $10^t$.

If $D(a6^{2t+j})\ne0$, the upper $m$ digits of the last $t$ decimal places all belong to $\{1,\ldots,9\}$. Each of the at most $9^m$ resulting windows has width $10^{m+1}$. It contains at most $\lfloor 10^{m+1}/2^t\rfloor+2$ multiples of $2^t$. Dividing by $K$ bounds the surviving proportion of designated blocks by $5(9/10)^m+2(9/25)^m$, independently of the other digits. The products of the other digits may be even.

Split the original word into disjoint blocks and a final remainder. The fraction with no designated block is $(1-K/8^L)^{\lfloor d/L\rfloor}$. At the first designated block, fix every digit outside it and apply the preceding bound. The proof gives the same estimate for eight-digit-alphabet products multiplied by any seed coprime to five, uniformly even if the seed varies with $d$.

## Relation to earlier results

Perez and Styer count the $(B-1)^d$ zero-free words in base $B$ and deduce ordinary density zero for persistence greater than one in their Theorem 2. Brier, Clavier, Gutsche and Naccache treat the pointwise persistence bound for odd **terminal** digits. Here the statistic is the second iterate and the sample is all original $d$-digit decimal inputs. [Perez and Styer](https://msp.org/involve/2015/8-3/involve-v8-n3-p06-p.pdf) · [Brier, Clavier, Gutsche and Naccache](https://arxiv.org/abs/2110.04263)

The Open Math Agents reductions distinguish the zero, even and odd cases. A further proposed reduction bounds exceptional exponents along geometric progressions with ratio and multiplier coprime to ten. The estimate above counts the preimages among original words and handles the even products that dominate the eight-digit alphabet. [Case split](https://github.com/lefttosolve2/open-math-agents/pull/5013) · [Geometric-progression estimate](https://github.com/lefttosolve2/open-math-agents/pull/146820)

## Lean replay

In `Arxiv.«2110.04263».WordSieve`, the main declarations are `original_finite`, `original_two_step`, `first_hit_partition`, `second_hit_error` and `eleven_exception_count`. Lean indexes a $d$-digit interval by $k=d-1$. The membership equivalence for the eleven-step exception set negates the literal canonical predicate. The last file checks the type of the upstream declaration directly. Independent Lean 4.33.1 elaboration and kernel replay at Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb` checked the canonical file and four notebook modules. All 40 named axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

From the notebook root, with `FC` set to the pinned checkout, run

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" PersistenceOriginalTwoStep)
```
