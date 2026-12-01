# Repairing weight-three weighing matrices

Let $W$ be any $n\times n$ matrix with entries in $\{-1,0,1\}$, and set
$$E(W)=\sum_{i,j}\big((WW^{\mathsf T}-3I)_{ij}\big)^2.$$
When $4\mid n$, there is a matrix $V$ with $VV^{\mathsf T}=3I$ and entries in $\{-1,0,1\}$ that differs from $W$ in at most $103E(W)$ individual positions. The construction keeps every row and column in the isolated weight-three blocks of $W$. For arbitrary $n$, those disjoint $4\times4$ blocks cover all but at most $17E(W)$ rows and the same number of columns. Both conclusions allow arbitrary initial row and column weights. [Repair theorem](WeighingThreeRepair.lean) · [Block count](WeighingThreePacking.lean) · [Canonical weighing-matrix predicate](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/WeighingMatrix.lean)

The linear dependence on $E$ is necessary. Erase any $s$ rows of any exact weight-three matrix. The resulting matrix has $E=9s$. Every exact repair costs at least $3s$ entries, since each erased row must acquire three nonzero entries. Restoring the starting matrix costs exactly $3s$. This also applies to a fixed number of erased rows in arbitrarily large admissible orders. The optimal universal repair constant lies between $1/3$ and $103$. [Exact erasure cost](WeighingThreeErasedRows.lean) · [Weight-three tiles](WeighingThreeTile.lean)

### Counting the rows outside isolated blocks

A row with zero Gram error has three nonzero entries. It meets any other row in zero or two nonzero positions, since their dot product is zero and the intersection has size at most three. Start at a row whose incident columns and all rows through them also have zero Gram error. Pairing its three columns forces four rows supported on the four triples of a four-element column set. A fifth row meeting the fourth column would meet one of those clean rows only once. This isolates the block on both sides, and restricting the dot products gives the original order-four weighing-matrix predicate. Any two such blocks sharing a row or column coincide. [Local frame](WeighingThreeLocalFrame.lean) · [Isolation](WeighingThreeIsolation.lean) · [Restricted matrix](WeighingThreeExactBlock.lean) · [Disjointness](WeighingThreeBlockPartition.lean)

The row and column Gram errors have equal total squared norm by cyclicity of trace. At most $E$ rows have nonzero error, and their total number of nonzero entries is at most $4E$. Columns with nonzero error therefore meet at most $4E$ rows. Clean columns that meet the damaged rows account for at most another $3\cdot4E$ rows. This gives the $17E$ bound. The uncovered row and column sets have equal cardinality $b$. If $4\mid n$, then $4\mid b$, and exact order-four tiles fill the uncovered submatrix. Across these rows, the original matrix has at most $3b+E$ nonzero entries and the replacement has exactly $3b$. Thus the edit count is at most $6b+E\le103E$. [Transpose identity](WeighingThreeGramEnergy.lean) · [Degree estimates](WeighingThreeDamage.lean) · [Exceptional rows](WeighingThreeStabilityBound.lean) · [Entry count](WeighingThreeEditCount.lean)

Best, Kharaghani and Ramp classify exact unit weighing matrices of weight three up to equivalence. Their Theorem 12 allows blocks of orders three and four. A real ternary matrix excludes the order-three block by parity. Chandrasekaran, Gandikota and Grigorescu state the real direct-sum classification explicitly in Theorem 10. Here the input may have positive Gram error. [Real weight-three classification](https://drops.dagstuhl.de/opus/volltexte/2015/5650/pdf/36.pdf#page=5) Wallis’ unrestricted conjecture in the pinned source asks for all weights $w\le4m$ at order $4m$ and remains open. [Best, Kharaghani and Ramp, §3.3](https://arxiv.org/pdf/1209.4581#page=6) · [OMA reduction for dense odd weights](https://github.com/lefttosolve2/open-math-agents/pull/149908) · [Previously checked growing weight range](https://github.com/vincentkoc/solved-conjectures/pull/1201)

## Canonical comparison

The pinned canonical module and 15 notebook modules passed fresh kernel replay. All 18 object parts matched the development build byte for byte. The 25 embedded axiom reports, all 127 non-internal declarations listed by Lean for the notebook modules, and six reports for this comparison used only standard axioms.

```lean
import WeighingThreeRepair
import WeighingThreeErasedRows

/-! Direct comparison with the canonical weighing-matrix predicate and the row-by-row edit count. -/

set_option pp.fullNames true

open Finset Matrix WeighingMatrix WeighingMatrix.ThreeStability

example {n : ℕ} (W : Square n) : IsWeighingMatrix 3 W ↔
    (∀ i j,W i j= -1 ∨ W i j=0 ∨ W i j=1) ∧ W*W.transpose=(3:ℤ) • 1 := Iff.rfl

example {n : ℕ} (W : Square n) :
    energy W=∑ i,∑ j,((W*W.transpose-(3:Square n)) i j)^2 := rfl

example {n : ℕ} (W U : Square n) :
    editCount W U=∑ i,(univ.filter fun j => W i j≠U i j).card := rfl

example {n : ℕ} {W : Square n} (ht : ∀ i j,W i j= -1 ∨ W i j=0 ∨ W i j=1) (hn : 4∣n) :
    ∃ V : Square n, IsWeighingMatrix 3 V ∧
      (∑ i,((univ.filter fun j => W i j≠V i j).card:ℤ))≤
        103*∑ i,∑ j,((W*W.transpose-(3:Square n)) i j)^2 := by
  obtain ⟨V,hv,_,_,he⟩ := repair_original ht hn
  exact ⟨V,hv,by simpa only [editCount,changedInRow,Nat.cast_sum,energy,gramError] using he⟩

example {n : ℕ} {V : Square n} (hv : IsWeighingMatrix 3 V) (S : Finset (Fin n)) :
    energy (eraseRows V S)=9*(S.card:ℤ) ∧ editCount (eraseRows V S) V=3*S.card ∧
      ∀ U : Square n,IsWeighingMatrix 3 U → 3*S.card≤editCount (eraseRows V S) U :=
  ⟨erased_energy hv S,erased_distance hv S,fun _ hu => erased_lower V hu S⟩

#print axioms WeighingMatrix.ThreeStability.isolated_stability
#print axioms WeighingMatrix.ThreeStability.remainder_bound
#print axioms WeighingMatrix.ThreeStability.repair_original
#print axioms WeighingMatrix.ThreeStability.erased_energy
#print axioms WeighingMatrix.ThreeStability.erased_distance
#print axioms WeighingMatrix.ThreeStability.erased_lower
```
