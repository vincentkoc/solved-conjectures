import Green51TightCircuitFamilies
import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-! # Intersecting pairs at the critical rank -/

open Finset
open scoped Classical
namespace Green51CircuitBoundary
variable {β : Type*}

/-- Intersecting colour classes cannot cover the pairs of an odd ground set of size at least five. -/
theorem kneser_count (Z : Finset β) {n : ℕ} (size : n = 2 * Z.card + 1) (large : 5 ≤ n)
    (A : β → Finset (Finset (Fin n)))
    (sized : ∀ z ∈ Z, (A z : Set (Finset (Fin n))).Sized 2)
    (meet : ∀ z ∈ Z, (A z : Set (Finset (Fin n))).Intersecting)
    (cover : (univ : Finset (Fin n)).powersetCard 2 ⊆ Z.biUnion A) : False := by
  have bound (z) (hz : z ∈ Z) : (A z).card ≤ n - 1 := by
    have lim := erdos_ko_rado (meet z hz) (sized z hz) (by omega)
    simpa using lim
  have sum := (card_le_card cover).trans ((card_biUnion_le).trans (sum_le_sum bound))
  simp only [card_powersetCard, card_univ, Fintype.card_fin, sum_const, smul_eq_mul] at sum
  have val : n.choose 2 = n * Z.card := by
    rw [Nat.choose_two_right, size]
    simp only [Nat.add_sub_cancel]
    rw [show (2 * Z.card + 1) * (2 * Z.card) = (2 * Z.card + 1) * Z.card * 2 by ring, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  change n.choose 2 ≤ Z.card * (n - 1) at sum
  rw [val, Nat.mul_comm Z.card] at sum
  have pos : 0 < Z.card := by omega
  have lt := Nat.mul_lt_mul_of_pos_right (show n - 1<n by omega) pos
  omega
end Green51CircuitBoundary

open Finset Green51CircuitMatching
open scoped Classical
namespace Green51CircuitBoundary
variable {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]

theorem missing_pair (C : Finset α) (Z : Finset β) (S : ι → Finset α) (Q : ι → Finset β)
    (size : C.card = 2 * Z.card + 1) (large : 5 ≤ C.card) (sc : ∀ i, S i ⊆ C) (qz : ∀ i, Q i ⊆ Z)
    (contract : ∀ U : Finset ι, (bits S U).card ≤ U.card + (bits Q U).card) :
    ∃ P ⊆ C, P.card = 2 ∧ ∀ i, ¬P ⊆ S i := by
  classical
  by_contra! covered
  have unionLim (T : Finset ι) := union_bound S Q T (fun U _ => contract U)
  have budget (T : Finset ι) : (T.biUnion S).card ≤ T.card + Z.card :=
    (unionLim T).trans (Nat.add_le_add_left (card_le_card (biUnion_subset.mpr fun i _ => qz i)) T.card)
  have small := rows_at_most_two size sc covered budget
  let f : Fin C.card ↪ α := C.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let pairs := (univ : Finset (Fin C.card)).powersetCard 2
  let A (z : β) := pairs.filter fun P => ∃ i, S i = P.map f ∧ Q i = {z}
  apply kneser_count Z size large A
  · intro z _ P hp
    exact (mem_powersetCard.mp (mem_filter.mp hp).1).2
  · intro z _ P hp R hr disj
    obtain ⟨pp, i, si, qi⟩ := mem_filter.mp hp
    obtain ⟨rr, j, sj, qj⟩ := mem_filter.mp hr
    have pq := (mem_powersetCard.mp pp).2
    have rq := (mem_powersetCard.mp rr).2
    have ds := (disjoint_map f).mpr disj
    have bound := unionLim {i, j}
    simp only [biUnion_insert, singleton_biUnion, si, sj, qi, qj, union_idempotent, card_singleton] at bound
    rw [card_union_of_disjoint ds, card_map, card_map, pq, rq] at bound
    have lim : ({i, j} : Finset ι).card ≤ 2 := card_le_two
    omega
  · intro P hp
    have two := (mem_powersetCard.mp hp).2
    have pc : P.map f ⊆ C := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := mem_map.mp hx
      exact (C.equivFin.symm a).property
    have sz : (P.map f).card = 2 := by simpa using two
    obtain ⟨i, hit⟩ := covered (P.map f) pc sz
    have eq : P.map f = S i := eq_of_subset_of_card_le hit (by rw [sz]; exact small i)
    have ss : (S i).card = 2 := eq ▸ sz
    obtain ⟨z, single⟩ := card_eq_one.mp (pair_label S Q size qz covered contract i (sc i) ss)
    have zz : z ∈ Z := qz i (by rw [single]; simp)
    exact mem_biUnion.mpr ⟨z, zz, mem_filter.mpr ⟨hp, i, eq.symm, single⟩⟩

end Green51CircuitBoundary
#print axioms Green51CircuitBoundary.kneser_count
#print axioms Green51CircuitBoundary.missing_pair
