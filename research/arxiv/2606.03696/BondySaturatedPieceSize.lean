import BondyLargeSeparatorPieces

/-! At a saturated cut, each separated piece is short enough for the Dirac path bound. -/

open Finset SimpleGraph

namespace Arxiv.«2606.03696».SeparatorCycles

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem saturated_piece_size {ι : Type*} [Fintype ι] {k : ℕ} (S : Finset V) (hS : S.card = k)
    (count : Fintype.card ι = k) (A : ι → Finset V)
    (disj : Pairwise fun i j => Disjoint (A i) (A j))
    (outside : ∀ i, Disjoint S (A i)) (nonempty : ∀ i, (A i).Nonempty)
    (closed : ∀ i, ∀ x ∈ A i, ∀ y, G.Adj x y → y ∈ S ∪ A i)
    (bound : ((Fintype.card V:ℝ)+k*(k-1))/(k+1) ≤ G.minDegree) (i : ι) :
    (A i).card + 2*k ≤ 2*G.minDegree + 1 := by
  classical
  let B := (univ : Finset ι).erase i
  have all : Disjoint S (univ.biUnion A) := by
    rw [Finset.disjoint_left]
    intro x hx h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    exact Finset.disjoint_left.mp (outside j) hx hj
  have total := Finset.card_le_univ (S ∪ univ.biUnion A)
  rw [card_union_of_disjoint all,card_biUnion (fun j _ z _ ne => disj ne),hS] at total
  have deg (j : ι) : G.minDegree + 1 ≤ k + (A j).card := hS ▸ piece_degree G S (A j) (nonempty j) (closed j)
  have summ := sum_le_sum (s := B) (fun j _ => deg j)
  rw [sum_const, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at summ
  have eq : ∑ j ∈ B, (A j).card + (A i).card = ∑ j, (A j).card := sum_erase_add _ _ (mem_univ i)
  have bc : B.card + 1 = k := by
    rw [← count, ← card_univ]
    exact card_erase_add_one (mem_univ i)
  have lower : k + B.card*(G.minDegree+1) + (A i).card ≤ Fintype.card V + B.card*k := by omega
  have hc : (k:ℝ) + B.card*(G.minDegree+1:ℝ) + (A i).card ≤ Fintype.card V + B.card*(k:ℝ) := by exact_mod_cast lower
  have he : (B.card:ℝ) + 1 = k := by exact_mod_cast bc
  have hb := (div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)).mp bound
  have result : ((A i).card:ℝ) + 2*k ≤ 2*(G.minDegree:ℝ) + 1 := by
    have hbc : (B.card:ℝ) = k - 1 := by linarith
    rw [hbc] at hc
    linarith only [hc,hb]
  exact_mod_cast result

#print axioms Arxiv.«2606.03696».SeparatorCycles.saturated_piece_size

end Arxiv.«2606.03696».SeparatorCycles
