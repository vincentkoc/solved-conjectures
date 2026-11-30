import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

/-! Comparing prime valuations of two factorials bounds the product of small-prime-supported degrees. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Nat
open scoped Classical
noncomputable section

theorem factorial_scale {p Y : ℕ} (prime : p.Prime) (py : p≤Y) (X : ℕ) :
    Y*X.factorial.factorization p≤4*X*Y.factorial.factorization p := by
  let a := X.factorial.factorization p
  let b := Y.factorial.factorization p
  have upper : (p-1)*a≤X := by dsimp [a];rw [Nat.sub_one_mul_factorization_factorial prime];omega
  have cut : p*(Y/p)≤Y := by simpa [mul_comm] using Nat.div_mul_le_self Y p
  have div := Nat.factorial_dvd_factorial cut
  have val := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr div p
  rw [Nat.factorization_factorial_mul prime] at val
  have v : Y/p≤b := (Nat.le_add_left _ _).trans val
  have one := (Nat.one_le_div_iff prime.pos).mpr py
  have remainder := Nat.mod_lt Y prime.pos
  have ident := Nat.mod_add_div Y p
  have smaller : Y≤2*p*b := by
    have prod := Nat.mul_le_mul_left p v
    have base := Nat.mul_le_mul_left p one
    nlinarith only [remainder,ident,prod,base]
  have pp : p≤2*(p-1) := by have := prime.two_le;omega
  change Y*a≤4*X*b
  calc
    _ ≤ 2*p*b*a := Nat.mul_le_mul_right _ smaller
    _ ≤ 4*((p-1)*a)*b := by nlinarith only [Nat.mul_le_mul_right (2*b*a) pp]
    _ ≤ _ := by gcongr

theorem smooth_product_divides {X Y : ℕ} (S : Finset ℕ) (range : S⊆Ico 1 (X+1))
    (smooth : ∀ n∈S,∀ p : ℕ,p.Prime → p∣n → p≤Y) :
    (∏ n∈S,n)^Y ∣ Y.factorial^(4*X) := by
  let P := ∏ n∈S,n
  have pos (n : ℕ) (h : n∈S) : 0<n := (mem_Ico.mp (range h)).1
  have pp : P≠0 := (prod_ne_zero_iff.mpr (fun n h => (pos n h).ne'))
  have dvd : P∣ X.factorial := by
    rw [←Finset.prod_Ico_id_eq_factorial]
    exact prod_dvd_prod_of_subset S _ id range
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ pp) (pow_ne_zero _ (Nat.factorial_ne_zero _))).mp
  intro p
  simp only [Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul]
  by_cases hp : p.Prime
  · by_cases py : p≤Y
    · have le := (Nat.factorization_le_iff_dvd pp (Nat.factorial_ne_zero X)).mpr dvd p
      exact (Nat.mul_le_mul_left Y le).trans (factorial_scale hp py X)
    · have no : ¬p∣P := by
        intro d
        obtain ⟨n,hn,hit⟩ := (hp.prime.dvd_finsetProd_iff id).mp d
        exact py (smooth n hn p hp hit)
      change Y*P.factorization p≤_
      rw [Nat.factorization_eq_zero_of_not_dvd no,mul_zero]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

#print axioms factorial_scale
#print axioms smooth_product_divides
end
end CunninghamChain.JonesFactorCounting
