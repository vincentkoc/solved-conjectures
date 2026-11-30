import HosoyaArcEnergyExpansion

/-! A triangular coefficient sequence with a large mean square and small first differences. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset
noncomputable section

def tentNat (M i : ℕ) := min i (32*M-i)
def tentCoeff (M i : ℕ) : ℝ := tentNat M i
def tentDiff (M : ℕ) : ℕ→ℝ
  | 0 => 0
  | i+1 => tentCoeff M (i+1)-tentCoeff M i

theorem tent_nonneg (M i : ℕ) : 0≤tentCoeff M i := Nat.cast_nonneg _

theorem tent_cap (M i : ℕ) : tentCoeff M i≤16*(M:ℝ) := by
  unfold tentCoeff
  exact_mod_cast (show tentNat M i≤16*M by unfold tentNat;omega)

theorem difference_cap (M i : ℕ) : |tentDiff M i|≤1 := by
  cases i with
  | zero => simp [tentDiff]
  | succ k =>
    have h : tentNat M (k+1)≤tentNat M k+1 ∧ tentNat M k≤tentNat M (k+1)+1 := by
      unfold tentNat;omega
    have a : (tentNat M (k+1):ℝ)≤tentNat M k+1 := by exact_mod_cast h.1
    have b : (tentNat M k:ℝ)≤tentNat M (k+1)+1 := by exact_mod_cast h.2
    rw [abs_le]
    unfold tentDiff tentCoeff
    constructor <;> linarith

theorem tent_eval_difference (M : ℕ) (z : ℂ) :
    (1-z)*arcEval (range (32*M)) (tentCoeff M) z =
      arcEval (range (32*M+1)) (tentDiff M) z := by
  let K := 32*M
  have endpt : tentCoeff M K=0 := by simp [K,tentCoeff,tentNat]
  have zero : tentCoeff M 0=0 := by simp [tentCoeff,tentNat]
  have extended : (∑ i∈range K,(tentCoeff M i:ℂ)*z^i)=
      ∑ i∈range (K+1),(tentCoeff M i:ℂ)*z^i := by rw [sum_range_succ,endpt];simp
  unfold arcEval
  change (1-z)*(∑ i∈range K,(tentCoeff M i:ℂ)*z^i)=∑ i∈range (K+1),(tentDiff M i:ℂ)*z^i
  rw [sub_mul,one_mul]
  nth_rw 1 [extended]
  rw [Finset.sum_range_succ' (f:=fun i => (tentCoeff M i:ℂ)*z^i),
    Finset.sum_range_succ' (f:=fun i => (tentDiff M i:ℂ)*z^i),zero]
  simp only [tentDiff,Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_sub,sub_mul]
  rw [mul_sum,sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem tent_square_mass (M : ℕ) :
    512*(M:ℝ)^3≤∑ i∈range (32*M),(tentCoeff M i)^2 := by
  let A := Ico (8*M) (16*M)
  have incl : A⊆range (32*M) := fun i hi => mem_range.mpr (by have := (mem_Ico.mp hi).2;omega)
  have one (i) (h : i∈A) : (8*(M:ℝ))^2≤(tentCoeff M i)^2 := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp h
    have nat : 8*M≤tentNat M i := by unfold tentNat;omega
    unfold tentCoeff
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast nat) _
  calc 512*(M:ℝ)^3 = ∑ _i∈A,(8*(M:ℝ))^2 := by
         have count : A.card=8*M := by dsimp [A];rw [Nat.card_Ico];omega
         simp [count,nsmul_eq_mul];ring
       _ ≤ ∑ i∈A,(tentCoeff M i)^2 := sum_le_sum one
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => sq_nonneg _)

#print axioms tent_eval_difference
#print axioms tent_square_mass
end
end Arxiv.«2211.10788».PrimeRotation
