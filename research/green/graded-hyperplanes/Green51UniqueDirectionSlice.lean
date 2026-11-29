import Green51GradedHyperplaneExceptions
import Green51TypicalSingleDirection

/-! # A lower bound for rows with exactly one missing direction -/

open scoped Pointwise

namespace Green51BoundaryPairs
open Green51DirectionCounts Green51EventCounts Green51ProfileLaws Green51DirectionProfiles Finset
open scoped Pointwise Classical
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]

noncomputable def uniqueRows (V : Type*) [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    (k : ℕ) := (menu V {k}).filter fun B => (missing B).card=1

theorem unique_incidence (q k : ℕ) (order : Fintype.card V=8*q) :
    (8*q-1) * (4*q).choose k * 2^k ≤ (uniqueRows V k).card +
      2*((8*q-1).choose 2 * (squareP^(2*q)).coeff k) := by
  have ds : (dirs V).card=8*q-1 := by simp [dirs,order]
  have half : Fintype.card V / 2=4*q := by omega
  have c₁ := first_menu (G:=V) {k}
  have c₂ := two_size_total q k order
  rw [half,ds] at c₁
  simp only [Green51ProfileLaws.weight,sum_singleton,←mul_assoc] at c₁
  rw [ds] at c₂
  rw [←c₁,←c₂,total_by_point,total_by_point,uniqueRows,card_filter,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro B _
  change (missing B).card.choose 1 ≤ (if (missing B).card=1 then 1 else 0) +
    2*(missing B).card.choose 2
  generalize (missing B).card=n
  simp only [Nat.choose_one_right]
  match n with
  | 0 => decide
  | 1 => decide
  | n+2 =>
    have step : (n+2).choose 2=(n+1)+(n+1).choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ (n+1) 1
    omega

theorem unique_rows_data {k : ℕ} (hk : 0<k) (large : 1<Fintype.card V)
    (B : Finset V) (hB : B∈uniqueRows V k) :
    B.card=k ∧ ∃ u : V, u≠0 ∧ B+B=univ.erase u := by
  classical
  obtain ⟨h,one⟩ := mem_filter.mp hB
  have size : B.card=k := by simpa [menu] using h
  have pos := card_pos.mp (show 0<(missing B).card from by omega)
  have bad := (hit_row large B).mp pos
  have ne : B≠∅ := (card_pos.mp (size ▸ hk)).ne_empty
  exact ⟨size,sole_missing B (bad.resolve_left ne) one⟩

end Green51BoundaryPairs

#print axioms Green51BoundaryPairs.uniqueRows
#print axioms Green51BoundaryPairs.unique_incidence
#print axioms Green51BoundaryPairs.unique_rows_data
