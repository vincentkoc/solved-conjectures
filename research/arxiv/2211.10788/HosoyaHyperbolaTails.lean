import HosoyaHyperbolaStrips

/-! The product cutoff and the two Vaughan tails inside a dyadic strip. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset
open scoped Classical

theorem truncate_columns {a m X : ℕ} (ap : 0<a) (ma : a≤m) (c : ℕ→ℂ) (z : ℂ) :
    (∑ n∈range (X+1),column X c z m n)=∑ n∈range (X/a+1),column X c z m n := by
  apply Eq.symm
  apply sum_subset (range_mono (Nat.succ_le_succ (Nat.div_le_self ..)))
  intro n _ outside
  have lt : X/a<n := by simpa using outside
  have ht := (Nat.div_lt_iff_lt_mul ap).mp lt
  have large : X<m*n := ht.trans_le (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left n ma)
  simp [column,large.not_ge]

theorem supported_strip {k M : ℕ} (hk : 0<k) (hM : 0<M) (b : ℤ)
    {s u a X : ℕ} (sp : 0<s) (ap : 0<a) (ax : a≤X)
    (leftRoom : 2*(M*(3*k+M)*s^4)≤u) (rightRoom : s^2≤u)
    (F : Finset ℕ) (located : F ⊆ Ico a (2*a)) (A c : ℕ→ℂ) {U : ℝ} (u0 : 0≤U)
    (lowerA : ∀ m≤u,A m=0) (lowerC : ∀ n≤u,c n=0)
    (weight : ∀ m∈F, ‖A m‖≤U) (coef : ∀ n, ‖c n‖≤1) :
    ‖∑ m∈F,A m*∑ n∈range (X+1),column X c (phase (angle k b M)) m n‖*s≤8*U*X := by
  let z := phase (angle k b M)
  let Y := X/a+1
  let S := Ico a (2*a)
  let A' (m : ℕ) := if m∈F then A m else 0
  have trim (m) (hm : m∈F) := truncate_columns (X:=X) ap (mem_Ico.mp (located hm)).1 c z
  have eq : (∑ m∈F,A m*∑ n∈range (X+1),column X c z m n)=
      ∑ m∈S,A' m*∑ n∈range Y,column X c z m n := by
    calc _ = ∑ m∈F,A' m*∑ n∈range Y,column X c z m n := by
               apply sum_congr rfl
               intro m hm
               simp only [trim m hm,A',if_pos hm,Y]
         _ = _ := sum_subset located fun i _ out => by simp [A',out]
  change ‖∑ m∈F,A m*∑ n∈range (X+1),column X c z m n‖*s≤_
  rw [eq]
  by_cases room : M*(3*k+M)*s^4≤a
  · by_cases many : s^2≤Y
    · have weights (m) (_ : m∈S) : ‖A' m‖≤U := by
        by_cases h : m∈F
        · simpa [A',h] using weight m h
        · simp [A',h,u0]
      have bd := strip_bound hk hM b X sp many room A' c u0 weights (fun n _ => coef n)
      have area : a*Y≤2*X := by
        dsimp [Y]
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm a (X/a)]
        have := Nat.div_mul_le_self X a
        omega
      have cap : (a:ℝ)*Y≤2*X := by exact_mod_cast area
      exact bd.trans (by nlinarith only [mul_le_mul_of_nonneg_left cap (by positivity : 0≤4*U)])
    · have empty (m) : (∑ n∈range Y,column X c z m n)=0 := by
        apply sum_eq_zero
        intro n hn
        have := mem_range.mp hn
        simp [column,lowerC n (by omega)]
      simp [empty]; positivity
  · have empty (m) (hm : m∈S) : A' m=0 := by
      have := (mem_Ico.mp hm).2
      simp [A',lowerA m (by omega)]
    rw [sum_eq_zero (fun m hm => by rw [empty m hm,zero_mul]),norm_zero,zero_mul]
    positivity

#print axioms supported_strip
end Arxiv.«2211.10788».PrimeRotation
