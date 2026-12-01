import EulerBrickPrimeOccupancy

/-! A bound at every valuation, and its cumulative cost in the product of all side lengths. -/

open Finset
namespace EulerBrick.Height

def valuation {n : ℕ} (s : Fin n → ℕ+) (p : ℕ) (i : Fin n) : ℕ :=
  (s i:ℕ).factorization p

theorem level_card {n p : ℕ} {s : Fin n → ℕ+} (brick : IsEulerHyperBrick n s)
    (hp : p.Prime) (cong : p%8=3 ∨ p%8=5) (t : ℕ) :
    (univ.filter fun i => valuation s p i=t).card ≤ p.sqrt+3 := by
  classical
  let S := univ.filter fun i => valuation s p i=t
  by_cases small : S.card < 3
  · change S.card ≤ _; omega
  have divides (i : Fin n) (hi : i ∈ S) : p^t ∣ (s i:ℕ) := by
    apply (hp.pow_dvd_iff_le_factorization (s i).2.ne').mpr
    exact (mem_filter.mp hi).2.ge
  have units (i : Fin n) (hi : i ∈ S) : ¬p ∣ (s i:ℕ)/p^t := by
    have eq := (mem_filter.mp hi).2
    rw [←eq]
    exact Nat.not_dvd_ordCompl hp (s i).2.ne'
  have bound := normalized_clique_bound brick hp cong (pow_pos hp.pos t) divides units (by omega)
  let m := S.card-3
  have eq : S.card=m+3 := by dsimp [m]; omega
  have eq' : (S.card:ℤ)=(m:ℤ)+3 := by exact_mod_cast eq
  have le : m*m ≤ p := by
    exact_mod_cast (show (m:ℤ)*m ≤ p by nlinarith only [bound,eq',Int.natCast_nonneg S.card])
  have upper := Nat.le_sqrt.mpr le
  change S.card ≤ _
  omega

theorem low_levels {n p : ℕ} {s : Fin n → ℕ+} (brick : IsEulerHyperBrick n s)
    (hp : p.Prime) (cong : p%8=3 ∨ p%8=5) (j : ℕ) :
    (univ.filter fun i => valuation s p i<j).card ≤ j*(p.sqrt+3) := by
  simpa only [sum_card_fiberwise_eq_card_filter,mem_range,sum_const,card_range,nsmul_eq_mul,Nat.cast_id] using
    sum_le_sum (s:=range j) (fun t _ => level_card brick hp cong t)

theorem valuation_budget {n p : ℕ} {s : Fin n → ℕ+} (brick : IsEulerHyperBrick n s)
    (hp : p.Prime) (cong : p%8=3 ∨ p%8=5) (J : ℕ) :
    ∑ j ∈ range J, (n-(j+1)*(p.sqrt+3)) ≤ ∑ i, valuation s p i := by
  classical
  let v := valuation s p
  have level (j : ℕ) : n-(j+1)*(p.sqrt+3) ≤ (univ.filter fun i => j<v i).card := by
    have low := low_levels brick hp cong (j+1)
    have eq := univ.card_filter_add_card_filter_not (fun i : Fin n => v i<j+1)
    simp only [card_univ,Fintype.card_fin,not_lt,Nat.succ_le_iff] at eq
    change (univ.filter fun i => v i<j+1).card ≤ _ at low
    omega
  calc ∑ j ∈ range J, (n-(j+1)*(p.sqrt+3)) ≤ ∑ j ∈ range J, (univ.filter fun i => j<v i).card :=
        sum_le_sum fun j _ => level j
    _ = ∑ i, ((range J).filter fun j => j<v i).card := by
        simp_rw [card_eq_sum_ones,sum_filter]
        rw [sum_comm]
    _ ≤ _ := sum_le_sum fun i _ => by
        simpa using card_le_card (show (range J).filter (fun j => j<v i) ⊆ range (v i) from
          fun j hj => mem_range.mpr (mem_filter.mp hj).2)

#print axioms EulerBrick.Height.level_card
#print axioms EulerBrick.Height.low_levels
#print axioms EulerBrick.Height.valuation_budget
end EulerBrick.Height
