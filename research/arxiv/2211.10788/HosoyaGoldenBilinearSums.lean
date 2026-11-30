import HosoyaHyperbolaTails

/-! A bilinear estimate for the two large factors in Vaughan's identity. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset
open scoped Classical

theorem bilinear_hyperbola {k M : ℕ} (hk : 0<k) (hM : 0<M) (b : ℤ)
    {s u X : ℕ} (sp : 0<s) (xp : 0<X)
    (leftRoom : 2*(M*(3*k+M)*s^4)≤u) (rightRoom : s^2≤u)
    (A c : ℕ→ℂ) {U : ℝ} (u0 : 0≤U)
    (lowerA : ∀ m≤u,A m=0) (lowerC : ∀ n≤u,c n=0)
    (weight : ∀ m∈Icc 1 X, ‖A m‖≤U) (coef : ∀ n, ‖c n‖≤1) :
    ‖∑ m∈Icc 1 X,A m*∑ n∈range (X+1),column X c (phase (angle k b M)) m n‖*s ≤
      (Nat.log 2 X+1:ℕ)*(8*U*X) := by
  let S := Icc 1 X
  let J := range (Nat.log 2 X+1)
  let term (m : ℕ) := A m*∑ n∈range (X+1),column X c (phase (angle k b M)) m n
  let F (i : ℕ) := S.filter (fun m => Nat.log 2 m=i)
  have maps (m) (hm : m∈S) : Nat.log 2 m∈J :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hm).2))
  have each (i) (hi : i∈J) : ‖∑ m∈F i,term m‖*s≤8*U*X := by
    have ax := (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.le_of_lt_succ (mem_range.mp hi))).trans
      (Nat.pow_log_le_self 2 xp.ne')
    have loc : F i ⊆ Ico (2^i) (2*2^i) := by
      intro m hm
      obtain ⟨h1,eq⟩ := mem_filter.mp hm
      have mp := (mem_Icc.mp h1).1
      rw [←eq]
      refine mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega),?_⟩
      simpa [pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (x:=m) (by decide : 1<2)
    exact supported_strip hk hM b sp (by positivity) ax leftRoom rightRoom _ loc A c u0 lowerA lowerC
      (fun m h => weight m (mem_filter.mp h).1) coef
  change ‖∑ m∈S,term m‖*s≤_
  rw [←sum_fiberwise_of_maps_to maps term]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le ..) (Nat.cast_nonneg _)).trans
  rw [sum_mul]
  simpa [J,nsmul_eq_mul] using sum_le_sum each

#print axioms bilinear_hyperbola
end Arxiv.«2211.10788».PrimeRotation
