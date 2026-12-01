import Green51RandomCoverThreshold
import Green51FrobeniusCoverBudgetSpectrum

/-! # deterministic and random covering on an explicit infinite family of odd extensions -/

open scoped Pointwise

open Green51FibreBalance Green51QuarticGraphs Green51PowerSubspaceCovers Green51PowerOrbitOptima
open scoped Classical

namespace Green51RandomFrobeniusShears

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

theorem fifteenth_index (m : ℕ) : (2^(15+m)-3).gcd (2^m-1) ≤ 32765 := by
  let d := (2^(15+m)-3).gcd (2^m-1)
  have first : d ∣ 2^(15+m)-3 := Nat.gcd_dvd_left _ _
  have second : d ∣ 32768*(2^m-1) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have positive : 0 < (2:ℕ)^m := by positivity
  have expand : 2^(15+m)-3 = 32765 + 32768*(2^m-1) := by
    rw [pow_add]
    norm_num
    omega
  have diff := Nat.dvd_sub first second
  have div : d ∣ 32765 := by
    simpa only [expand, Nat.add_sub_cancel] using diff
  exact Nat.le_of_dvd (by decide) div

theorem subfield_separation (j : ℕ) (dim : Module.finrank F K = 117*(6*j+1)) :
    attainable K (78*(6*j+1)) 15 ∧
    ∀ (u z : Option (Fin (78*(6*j+1))) → K), (∀ i, u i ≠ 0) →
      success u z 15 * 2^(39*(6*j+1)) ≤ 65530 := by
  refine ⟨(subfield_contrast j dim).1, ?_⟩
  intro u z nu
  let m := 117*(6*j+1)
  let l := 78*(6*j+1)
  let r := 39*(6*j+1)
  let P := success u z 15
  have positive : 0 ≤ P := success_nonneg u z 15
  have large : 2 ≤ m := by dsimp [m]; omega
  have odd : Odd m := ⟨351*j+58,by dsimp [m];omega⟩
  have rate := index_bound dim large odd u z nu 15
  have le := effective_rank_lt u none (nu none)
  have dim_bound : effectiveRank u ≤ l := by
    simpa [l, Fintype.card_option, Nat.lt_succ_iff] using le
  have index : (((2^(15+m)-3).gcd (2^m-1) : ℕ) : ℚ) ≤ 32765 := by
    exact_mod_cast fifteenth_index m
  let g := (2^(15+m)-3).gcd (2^m-1)
  have gnon : 0 ≤ (g : ℚ) := Nat.cast_nonneg g
  have rank_power : (2:ℚ)^effectiveRank u ≤ 2^l := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) dim_bound
  have cap : P*(2^m-1 : ℕ) ≤ (2:ℚ)^l*32765 := rate.trans
    (mul_le_mul rank_power index gnon (pow_nonneg (by norm_num) l))
  have large_q : (2:ℕ)^m ≤ (2^m-1)*2 := by
    have low : 1 ≤ m := by omega
    have : 2 ≤ (2:ℕ)^m := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) low
    omega
  have qle : (2:ℚ)^m ≤ (2^m-1 : ℕ)* (2:ℚ) := by exact_mod_cast large_q
  have bound : P*2^m ≤ (2:ℚ)^l*65530 := calc
    _ ≤ P*((2^m-1 : ℕ)*(2:ℚ)) := mul_le_mul_of_nonneg_left qle positive
    _ = (P*(2^m-1 : ℕ))*2 := (mul_assoc _ _ _).symm
    _ ≤ ((2:ℚ)^l*32765)*2 := mul_le_mul_of_nonneg_right cap (by norm_num)
    _ = _ := by ring
  have split : m = l+r := by dsimp [m,l,r];omega
  rw [split,pow_add] at bound
  have rearrange : (P*2^r)*(2:ℚ)^l ≤ 65530*(2:ℚ)^l := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using bound
  exact le_of_mul_le_mul_right rearrange (by positivity)

end Green51RandomFrobeniusShears

#print axioms Green51RandomFrobeniusShears.fifteenth_index
#print axioms Green51RandomFrobeniusShears.subfield_separation
