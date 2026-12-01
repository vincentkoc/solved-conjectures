import Green51RandomCoverThreshold
import Green51FrobeniusCubicGCD

/-! # uniform dyadic probability transition for all Frobenius powers -/

open scoped Pointwise

open Green51FibreBalance Green51QuarticGraphs Green51PowerSubspaceCovers Green51PowerOrbitOptima
open scoped Classical

namespace Green51RandomFrobeniusShears

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

theorem scaled_upper {m e L t : ℕ} {P : ℚ} (hm : 0 < m) (nonneg : 0 ≤ P)
    (rate : P * (2^m-1 : ℕ) ≤ (2:ℚ)^L * ((2^(e+m)-3).gcd (2^m-1) : ℕ))
    (small : L + 3*Nat.sqrt m + t + 1 ≤ m) (high : 2 ≤ e+m) :
    P * 2^t ≤ 1 := by
  have g := Green51FrobeniusCubicOrbit.exponent_gcd m (e+m) hm high
  rw [Nat.gcd_comm] at g
  have six : (6:ℕ)^Nat.sqrt m ≤ 2^(3*Nat.sqrt m) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have lower : (2:ℕ)^(m-1) ≤ 2^m-1 := by
    have split : m = (m-1)+1 := by omega
    have id : (2:ℕ)^m = 2^(m-1)*2 := by conv_lhs => rw [split,pow_succ]
    have pos : 0 < (2:ℕ)^(m-1) := by positivity
    omega
  have rg : (((2^(e+m)-3).gcd (2^m-1) : ℕ) : ℚ) ≤ 2^(3*Nat.sqrt m) := by
    exact_mod_cast g.trans six
  have cap : P*2^(m-1) ≤ (2:ℚ)^(L+3*Nat.sqrt m) := calc
    _ ≤ P*(2^m-1 : ℕ) := mul_le_mul_of_nonneg_left (by exact_mod_cast lower) nonneg
    _ ≤ _ := rate
    _ ≤ 2^L*((2:ℚ)^(3*Nat.sqrt m)) := mul_le_mul_of_nonneg_left rg (by positivity)
    _ = _ := (pow_add _ _ _).symm
  have ex := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L+3*Nat.sqrt m+t ≤ m-1)
  have scale : (2:ℚ)^(L+3*Nat.sqrt m+t) ≤ 2^(m-1) := by exact_mod_cast ex
  have le := (mul_le_mul_of_nonneg_left scale nonneg).trans cap
  rw [pow_add] at le
  have rearrange : (P*2^t)*2^(L+3*Nat.sqrt m) ≤ 1*(2:ℚ)^(L+3*Nat.sqrt m) := by
    simpa only [one_mul,mul_assoc,mul_left_comm,mul_comm] using le
  exact le_of_mul_le_mul_right rearrange (by positivity)

theorem dyadic_transition {m : ℕ} (dim : Module.finrank F K = m) (hm : 2 ≤ m) (odd : Odd m)
    (u z : I → K) (nu : ∀ i, u i ≠ 0) (e t : ℕ) :
    (effectiveRank u + 3*Nat.sqrt m + t + 1 ≤ m → success u z e * 2^t ≤ 1) ∧
    (m+t ≤ effectiveRank u → (1-success u z e) * 2^t ≤ 1) := by
  constructor
  · intro small
    exact scaled_upper (by omega) (success_nonneg u z e) (index_bound dim hm odd u z nu e) small (by omega)
  · intro large
    have rc : (orbit K (2^(e+m)-3)).card ≤ 2^m := by
      have card : Fintype.card K = 2^m := by
        rw [Module.card_eq_pow_finrank (K := F), ZMod.card, dim]
      simpa only [← card] using (orbit K (2^(e+m)-3)).card_le_univ
    let P := success u z e
    by_cases hp : P ≤ 1
    · have low : (2:ℚ)^(m+t) ≤ 2^effectiveRank u := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) large
      have cap : (1-P)*2^(m+t) ≤ (2:ℚ)^m := calc
        _ ≤ (1-P)*2^effectiveRank u := mul_le_mul_of_nonneg_left low (by linarith)
        _ ≤ _ := (threshold dim hm odd u z nu e).2
        _ ≤ _ := by exact_mod_cast rc
      rw [pow_add] at cap
      have le : ((1-P)*2^t)*2^m ≤ 1*(2:ℚ)^m := by
        simpa only [one_mul,mul_assoc,mul_left_comm,mul_comm] using cap
      exact le_of_mul_le_mul_right le (by positivity)
    · have hn : 1-P ≤ 0 := by linarith
      exact (mul_nonpos_of_nonpos_of_nonneg hn (by positivity : 0≤(2:ℚ)^t)).trans (by norm_num)

end Green51RandomFrobeniusShears

#print axioms Green51RandomFrobeniusShears.scaled_upper
#print axioms Green51RandomFrobeniusShears.dyadic_transition
