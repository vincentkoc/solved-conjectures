import TernaryDigitLaw

/-! The finite law counts the canonical base-three digits on any translated interval
of length twice a power of three. -/
namespace Arxiv.«2107.12475».DigitFrequency
open Finset

def actual (n : ℕ) := (Nat.digits 3 (2^n)).count 2

theorem first_trit (a : ℕ) :
    (2^a)%3 = (if a%2=0 then 1 else 2) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    split <;> rename_i h <;> simp only [show 2%3=2 by decide] <;> split <;> omega

theorem paired_weights {R : Type*} [CommSemiring R] (z : R) (a : ℕ) :
    z ^ twos 1 (2^a) + z ^ twos 1 (2^(a+1)) = 1+z := by
  simp only [twos,add_zero,first_trit]
  by_cases h : a%2=0
  · have hn : (a+1)%2≠0 := by omega
    simp [h,hn]
  · have hn : (a+1)%2=0 := by omega
    simp [h,hn,add_comm]

theorem interval_generating {R : Type*} [CommSemiring R] (z : R) (A m : ℕ) :
    ∑ i : Fin (3^m*2), z ^ twos (1+m) (2^(A+i)) = (1+z)*(2+z)^m := by
  let e : Fin (3^m) × Fin 2 ≃ Fin (3^m*2) := finProdFinEquiv
  have split (i : Fin (3^m)) (j : Fin 2) :
      2^(A+(e (i,j):ℕ)) = term (A+j) 0 1 i := by
    change 2^(A+((j:ℕ)+2*i)) = 2^((A+j)+2*(3^0*1)*i)
    congr 1
    ring
  calc
    _ = ∑ v : Fin (3^m) × Fin 2, z ^ twos (1+m) (2^(A+(e v:ℕ))) := (e.sum_comp _).symm
    _ = ∑ j : Fin 2, ∑ i : Fin (3^m), z ^ twos (1+m) (term (A+j) 0 1 i) := by
      rw [Fintype.sum_prod_type,sum_comm]
      simp only [split]
    _ = ∑ j : Fin 2, z ^ twos 1 (2^(A+j)) * (2+z)^m := by
      apply sum_congr rfl
      intro j _
      exact progression_generating z _ 0 1 m (by decide)
    _ = _ := by rw [←sum_mul,Fin.sum_univ_two];simpa using congrArg (·*(2+z)^m) (paired_weights z A)

def exceptions (A N h : ℕ) : Finset (Fin N) :=
  univ.filter (fun i => actual (A+i) ≤ h)

theorem lower_tail (A m h : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ((exceptions A (3^m*2) h).card : ℝ)*z^h ≤ (1+z)*(2+z)^m := by
  classical
  let S := exceptions A (3^m*2) h
  rw [←interval_generating z A m]
  calc
    _ = ∑ i ∈ S, z^h := by simp [S]
    _ ≤ ∑ i ∈ S, z^twos (1+m) (2^(A+(i:ℕ))) := by
      apply sum_le_sum
      intro i hi
      have le := (mem_filter.mp hi).2
      apply pow_le_pow_of_le_one hz hz'
      exact (twos_le_original _ _).trans le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)

theorem interval_counterexamples (A m : ℕ) :
    (univ.filter (fun i : Fin (3^m*2) => 2 ∉ Nat.digits 3 (2^(A+i)))).card ≤ 2^m := by
  have h := lower_tail A m 0 (z:=0) le_rfl (by norm_num)
  have bound : (exceptions A (3^m*2) 0).card ≤ 2^m := by
    exact_mod_cast (show ((exceptions A (3^m*2) 0).card : ℝ) ≤ (2:ℝ)^m by simpa using h)
  simpa [exceptions,actual,List.count_eq_zero] using bound

#print axioms Arxiv.«2107.12475».DigitFrequency.first_trit
#print axioms Arxiv.«2107.12475».DigitFrequency.paired_weights
#print axioms Arxiv.«2107.12475».DigitFrequency.interval_generating
#print axioms Arxiv.«2107.12475».DigitFrequency.lower_tail
#print axioms Arxiv.«2107.12475».DigitFrequency.interval_counterexamples
end Arxiv.«2107.12475».DigitFrequency
