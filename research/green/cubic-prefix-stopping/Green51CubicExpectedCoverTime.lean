import Green51CubicFirstSuccessfulPrefix

/-! # finite expectation and two-sided tail formula for coverage -/

open scoped Pointwise

open Filter Finset Module Green51FibreBalance Green51PowerOrbitOptima Green51EvenRelationCovers
open scoped Topology Classical BigOperators

namespace Green51CubicStoppingTimes

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem chance_unit (z : ℕ → K) (e n : ℕ) : 0 ≤ prefixChance z e n ∧ prefixChance z e n ≤ 1 := by
  rw [prefixChance,probability_denominator,Fintype.card_fin]
  have pos : 0 < (Fintype.card (Kˣ×K):ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨by positivity,(div_le_one (pow_pos pos n)).mpr ?_⟩
  have h := card_le_univ (allCovers (fun i : Fin n => z i) e)
  simp only [Fintype.card_fun,Fintype.card_fin] at h
  exact_mod_cast h

noncomputable def upperTail (z : ℕ → K) (e m b : ℕ) : ℝ := 1-prefixChance z e (2*m+b)

noncomputable def lowerTail (z : ℕ → K) (e m b : ℕ) : ℝ :=
  if b < 2*m then prefixChance z e (2*m-1-b) else 0

theorem tail_bounds {m : ℕ} (hm : 2 ≤ m) (dim : finrank F K=m) (z : ℕ → K) (e b : ℕ)
    (full : ∀ s : K,s≠0 ↔ s∈orbit K (2^(e+m)-3)) :
    |upperTail z e m b| ≤ (1/2:ℝ)^b ∧ |lowerTail z e m b| ≤ (1/2:ℝ)^b := by
  constructor
  · rw [upperTail,abs_of_nonneg (sub_nonneg.mpr (chance_unit z e _).2)]
    exact (physical_tails hm dim (fun i : Fin (2*m+b) => z i) e b full).2 (by simp)
  · unfold lowerTail
    split_ifs with hb
    · rw [abs_of_nonneg (chance_unit z e _).1]
      exact (physical_tails hm dim (fun i : Fin (2*m-1-b) => z i) e b full).1
        (by rw [Fintype.card_fin];omega)
    · rw [abs_zero];positivity

noncomputable def meanTime (z : ℕ → K) (e : ℕ) : ℝ := ∑' n : ℕ,(1-prefixChance z e n)

theorem tail_summable {m : ℕ} (hm : 2 ≤ m) (dim : finrank F K=m) (z : ℕ → K) (e : ℕ)
    (full : ∀ s : K,s≠0 ↔ s∈orbit K (2^(e+m)-3)) : Summable (fun n => 1-prefixChance z e n) := by
  have geo := summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)
  apply (summable_nat_add_iff (2*m)).mp
  apply Summable.of_nonneg_of_le (fun n => sub_nonneg.mpr (chance_unit z e _).2) _ geo
  intro n
  rw [Nat.add_comm n]
  exact (le_abs_self _).trans (tail_bounds hm dim z e n full).1

theorem mean_is_limit {m : ℕ} (hm : 2 ≤ m) (dim : finrank F K=m) (z : ℕ → K) (e : ℕ)
    (full : ∀ s : K,s≠0 ↔ s∈orbit K (2^(e+m)-3)) :
    Tendsto (fun N => (∑ w : Fin N → Kˣ×K,(cappedTime z e N w:ℝ))/Fintype.card (Fin N → Kˣ×K))
      atTop (𝓝 (meanTime z e)) :=
  (tail_summable hm dim z e full).hasSum.tendsto_sum_nat.congr (fun N => (expected_capped z e N).symm)

theorem centered {m : ℕ} (hm : 2 ≤ m) (dim : finrank F K=m) (z : ℕ → K) (e : ℕ)
    (full : ∀ s : K,s≠0 ↔ s∈orbit K (2^(e+m)-3)) :
    meanTime z e-2*(m:ℝ)=(∑' b,upperTail z e m b)-(∑' b,lowerTail z e m b) := by
  have neg : (∑' b,lowerTail z e m b)=∑ k∈range (2*m),prefixChance z e k := by
    rw [tsum_eq_sum (s := range (2*m)) (fun k hk => by simp [lowerTail,show ¬k < 2*m from fun h => hk (mem_range.mpr h)])]
    refine Eq.trans ?_ (sum_range_reflect (prefixChance z e) (2*m))
    apply sum_congr rfl
    intro k hk
    simp [lowerTail,mem_range.mp hk]
  have eq := (tail_summable hm dim z e full).sum_add_tsum_nat_add (2*m)
  change _ + (∑' b : ℕ,(1-prefixChance z e (b+2*m)))=meanTime z e at eq
  rw [sum_sub_distrib] at eq
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_one] at eq
  have pos : (∑' b : ℕ,(1-prefixChance z e (b+2*m)))=∑' b,upperTail z e m b :=
    tsum_congr (fun b => by rw [Nat.add_comm b];rfl)
  rw [pos] at eq
  rw [neg]
  linarith only [eq]

end Green51CubicStoppingTimes

#print axioms Green51CubicStoppingTimes.chance_unit
#print axioms Green51CubicStoppingTimes.upperTail
#print axioms Green51CubicStoppingTimes.lowerTail
#print axioms Green51CubicStoppingTimes.tail_bounds
#print axioms Green51CubicStoppingTimes.meanTime
#print axioms Green51CubicStoppingTimes.tail_summable
#print axioms Green51CubicStoppingTimes.mean_is_limit
#print axioms Green51CubicStoppingTimes.centered
