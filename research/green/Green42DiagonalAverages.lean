import Mathlib

/-! Above the bandwidth, the total of a symmetric Toeplitz square has constant increments. -/

open Finset Filter
open scoped Topology

namespace Green42DiagonalAverages

def square (a : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ i ∈ range L,∑ j ∈ range L,a (Nat.dist i j)

def row (a : ℕ → ℝ) (N : ℕ) : ℝ := a 0+2*∑ j ∈ range (N-1),a (j+1)

theorem border (a : ℕ → ℝ) (L : ℕ) :
    (∑ i ∈ range L,a (Nat.dist i L))=∑ j ∈ range L,a (j+1) := by
  rw [← sum_range_reflect (fun j => a (j+1)) L]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [Nat.dist_eq_sub_of_le h.le]
  congr 1
  omega

theorem step (a : ℕ → ℝ) (L : ℕ) :
    square a (L+1)=square a L+a 0+2*∑ j ∈ range L,a (j+1) := by
  unfold square
  rw [sum_range_succ]
  simp_rw [sum_range_succ]
  rw [sum_add_distrib,border,Nat.dist_self]
  have ht : (∑ j ∈ range L,a (Nat.dist L j))=∑ j ∈ range L,a (j+1) := by
    simpa only [Nat.dist_comm L] using border a L
  rw [ht]
  ring

theorem affine (a : ℕ → ℝ) {N : ℕ} (hN : 0<N) (off : ∀ j, N ≤ j → a j=0) (r : ℕ) :
    square a (N+r)=square a N+(r:ℝ)*row a N := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ,step,ih,Nat.cast_succ]
    have h : (∑ j ∈ range (N-1),a (j+1))=∑ j ∈ range (N+r),a (j+1) := by
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      exact off _ (by simp at hj; omega)
    rw [← h,row]
    ring

theorem ratio_limit (u v t : ℝ) (ht : 0<t) :
    Tendsto (fun r : ℕ => (u+(r:ℝ)*v)/(t+r)) atTop (𝓝 v) := by
  have z : Tendsto (fun r : ℕ => ((t+(r:ℝ))⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have hh := (tendsto_const_nhds (x:=v)).add ((tendsto_const_nhds (x:=u-t*v)).mul z)
  have f (r : ℕ) : v+(u-t*v)*(t+(r:ℝ))⁻¹=(u+(r:ℝ)*v)/(t+r) := by
    have pos : 0<t+(r:ℝ) := by positivity
    field_simp
    ring
  simpa only [mul_zero,add_zero] using hh.congr' (Eventually.of_forall f)

end Green42DiagonalAverages
