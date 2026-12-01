# Ordered generating pairs in the equal-sign product of symmetric groups

Write $g_n$ for the number of ordered generating pairs of $S_n$, $a_n=|\operatorname{Aut}(S_n)|$, and $g_{m,n}$ for the corresponding count in Fernandes’ subgroup $\Gamma_{m\oplus n}=\{(x,y):\operatorname{sgn}x=\operatorname{sgn}y\}$. The counts in the canonical group are
$$
3g_{m,n}=g_mg_n\quad(m>n\ge2,\ m\ge5),\qquad
3g_{n,n}=g_n^2-3a_n g_n\quad(n\ge5).
$$
The equal-degree formula includes the outer automorphisms in degree six. Both formulas count ordered pairs of actual elements, including all choices of orientation. [Unequal degrees](FernandesAlignedPairs.lean) · [Equal degrees](FernandesDiagonalCount.lean) · [Fernandes’ paper](https://arxiv.org/abs/2605.12342)

For a finite group $G$ put $P(G)=\#\{(x,y):\langle x,y\rangle=G\}/|G|^2$, and $p_n=P(S_n)$. For $m>n$ in the displayed range, $P(\Gamma_{m\oplus n})=4p_mp_n/3$. On the diagonal the correction to $4p_n^2/3$ is $-4a_np_n/(n!)^2$. For every $m\ge n\ge5$ the absolute discrepancy from $4p_mp_n/3$ is at most $8/n$. Consequently, along any sequence with smaller degree tending to infinity, $P(\Gamma_{m\oplus n})\to3/4$. In Lean this last implication takes the ordinary symmetric-group limit $p_n\to3/4$ as a hypothesis. Dixon’s classical theorem gives it: the probability of generating either $S_n$ or $A_n$ tends to one, and both permutations are even with probability one fourth. [Finite probabilities](FernandesLikelihood.lean) · [Transfer theorem](FernandesProbabilityTransfer.lean) · [Dixon](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1r56)

There are three possible pairs of signs for generators of a symmetric group. Swapping the generators and multiplying the first by the second gives bijections among the three classes. A pair in the equal-sign product with surjective projections is a pair of ordinary generating pairs with the same sign pattern. The first Goursat kernel of a proper subdirect subgroup must be trivial. In unequal degrees this would give an injection into the smaller symmetric group and a surjection onto the larger one. In equal degrees every proper candidate lies on the graph of a unique automorphism. Conversely every automorphism preserves the alternating subgroup, so each graph supplies exactly $g_n$ failures. This use of automorphism orbits is related to Hall’s enumeration for direct powers. [Subdirect kernels](FernandesSubdirectFibres.lean) · [Sign classes](FernandesParityPatterns.lean) · [Automorphism graphs](FernandesDiagonalGraphs.lean) · [Hall](https://doi.org/10.1093/qmath/os-7.1.134)

For the explicit error, an automorphism is determined by the images of a full cycle and an adjacent transposition. The image of the transposition squares to the identity, so returns the point zero after two steps. There are at most $2(n-1)!$ permutations with that property: either zero is fixed, or deleting it marks a fixed point of a permutation on the remaining letters. Burnside’s orbit formula counts the latter pointed permutations. Thus $a_n\le2n!(n-1)!$. [Automorphism estimate](FernandesAutomorphismBound.lean)

The original declaration asks for existence. Kenta Kitamura already proved that statement, using Goursat kernels and alternating subgroups in the proof. The results above give finite counts and a probability transfer on the same group. Independent replay rebuilt the pinned canonical module and nine notebook modules. Twelve object parts agreed byte for byte. The 19 embedded reports, 69 named declarations and four reports for the source comparison below used only standard axioms. [Canonical declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2605.12342/Conjecture1.lean) · [Kitamura’s proof](https://github.com/KitaKen1/fernandes-conjecture-1-lean/tree/c9360c5608ed2bb3bb5670a68d683cd5a83089d6) · [DeepMind proof link](https://github.com/google-deepmind/formal-conjectures/pull/4868)

## Canonical comparison

```lean
import FernandesProbabilityTransfer

/-! Direct comparison with the canonical equal-sign kernel and its ordered generating pairs. -/

set_option pp.fullNames true

open Equiv.Perm Subgroup Filter Topology Arxiv.«2605.12342» Arxiv.«2605.12342».GeneratingPairs

example (m n : ℕ) : gammaSubgroup m n = (signDiffHom m n).ker := rfl

example (m n : ℕ) : GenPair (gammaSubgroup m n) =
    {p : gammaSubgroup m n × gammaSubgroup m n // Subgroup.closure {p.1,p.2} = ⊤} := rfl

example {m n : ℕ} (hm : 5 ≤ m) (hn : 2 ≤ n) (hlt : n < m) :
    3*Nat.card {p : gammaSubgroup m n × gammaSubgroup m n // Subgroup.closure {p.1,p.2}=⊤} =
      Nat.card (GenPair (Equiv.Perm (Fin m)))*Nat.card (GenPair (Equiv.Perm (Fin n))) :=
  unequal_count hm hn hlt

example {n : ℕ} (hn : 5 ≤ n) :
    3*Nat.card {p : gammaSubgroup n n × gammaSubgroup n n // Subgroup.closure {p.1,p.2}=⊤}+
      3*Nat.card (Equiv.Perm (Fin n) ≃* Equiv.Perm (Fin n))*Nat.card (GenPair (Sym n))=
      Nat.card (GenPair (Sym n))^2 := diagonal_count hn

example {m n : ℕ} (hn : 5 ≤ n) (hmn : n ≤ m) :
    |likelihood (gammaSubgroup m n)-4/3*likelihood (Equiv.Perm (Fin m))*likelihood (Equiv.Perm (Fin n))|
      ≤ 8/n := transfer_error hn hmn

example (hD : Tendsto (fun n : ℕ => likelihood (Equiv.Perm (Fin n))) atTop (𝓝 (3/4:ℝ)))
    (m n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (hmn : ∀ᶠ k in atTop,n k ≤ m k) :
    Tendsto (fun k => likelihood (gammaSubgroup (m k) (n k))) atTop (𝓝 (3/4:ℝ)) :=
  dixon_transfer hD m n hn hmn

#print axioms Arxiv.«2605.12342».GeneratingPairs.unequal_count
#print axioms Arxiv.«2605.12342».GeneratingPairs.diagonal_count
#print axioms Arxiv.«2605.12342».GeneratingPairs.transfer_error
#print axioms Arxiv.«2605.12342».GeneratingPairs.dixon_transfer
```
