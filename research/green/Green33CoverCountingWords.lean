import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Counting completions of a prefix from a short list of anchors and a small set. -/
open Finset
namespace Green33CoverCounting
variable {G : Type*} [Fintype G] [DecidableEq G]

def inside {r : ℕ} (X : Finset G) (v : Fin r → G) := univ.filter fun i => v i∈X

def completions (X : Finset G) (r m : ℕ) : Finset (Fin r → G) :=
  univ.filter fun v => m ≤ (inside X v).card

/-- Each coordinate in the container contributes a factor q to the enumerator. -/
theorem completion_count (q : ℕ) (qp : 0<q) (X : Finset G) (small : q*X.card≤Fintype.card G) (r m : ℕ) :
    (completions X r m).card*q^m ≤ (2*Fintype.card G)^r := by
  classical
  let w (i : Fin r) (x : G) := if x∈X then q else 1
  have factor (v : Fin r → G) : (∏ i,w i (v i))=q^(inside X v).card := by
    have eq (i : Fin r) : w i (v i) = if i∈inside X v then q else 1 := by simp [w,inside]
    simp_rw [eq,Fintype.prod_ite_mem,prod_const]
  have bound (v : Fin r → G) (hv : v∈completions X r m) : q^m ≤ ∏ i,w i (v i) := by
    rw [factor]
    exact Nat.pow_le_pow_right qp (mem_filter.mp hv).2
  have h := (sum_le_sum bound).trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  have eq : (∑ v : Fin r → G,∏ i,w i (v i))=∏ i,∑ x,w i x := by
    simpa using sum_prod_piFinset (univ : Finset G) w
  have b (i : Fin r) : ∑ x,w i x ≤ 2*Fintype.card G := by
    calc
      _ ≤ ∑ x : G, ((if x∈X then q else 0)+1) := sum_le_sum fun x _ => by by_cases hx : x∈X <;> simp [w,hx]
      _ = X.card*q+Fintype.card G := by rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter]; simp
      _ ≤ _ := by rw [mul_comm] at small; omega
  rw [eq] at h
  simpa using h.trans (prod_le_prod' fun i _ => b i)

def possible {s r t : ℕ} (q m : ℕ) (X : (Fin s→G) → (Fin t→G) → Finset G)
    (u : Fin s→G) : Finset (Fin r→G) :=
  (univ.filter fun p => q*(X u p).card ≤ Fintype.card G).biUnion fun p => completions (X u p) r m

/-- The union over all prefix words and anchor words pays for each anchor once. -/
theorem prefixes_count {s r t : ℕ} (q m : ℕ) (qp : 0<q)
    (X : (Fin s→G) → (Fin t→G) → Finset G) :
    (∑ u : Fin s→G, (possible (r:=r) q m X u).card)*q^m ≤
      (Fintype.card G)^s*(Fintype.card G)^t*(2*Fintype.card G)^r := by
  classical
  have row (u : Fin s→G) : (possible (r:=r) q m X u).card*q^m ≤ (Fintype.card G)^t*(2*Fintype.card G)^r := by
    let P := univ.filter fun p : Fin t→G => q*(X u p).card ≤ Fintype.card G
    have a : (possible (r:=r) q m X u).card ≤ ∑ p ∈ P,(completions (X u p) r m).card := card_biUnion_le
    calc
      _ ≤ (∑ p ∈ P,(completions (X u p) r m).card)*q^m := Nat.mul_le_mul_right _ a
      _ = _ := sum_mul ..
      _ ≤ ∑ _p ∈ P,(2*Fintype.card G)^r := sum_le_sum fun p hp => completion_count q qp (X u p) (mem_filter.mp hp).2 r m
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        apply Nat.mul_le_mul_right
        simpa using card_le_univ P
  rw [sum_mul]
  simpa [mul_assoc] using sum_le_sum (s:=univ) (fun u _ => row u)

#print axioms completion_count
#print axioms prefixes_count
end Green33CoverCounting
