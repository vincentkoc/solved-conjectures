import Green42WindowShiftDegrees

/-! First and second variations of the real autocorrelation at an integer shift. -/

open Finset Green42WindowShiftDegrees

namespace Green42WindowCorrelationSums

def lag (N j : ℕ) (u v : ℕ → ℝ) : ℝ := ∑ i ∈ range (N-j), u i*v (i+j)

theorem left_part (N j : ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ range N, if i+j<N then u i else 0) = ∑ i ∈ range (N-j), u i := by
  have hn : N-j+(N-(N-j))=N := by omega
  conv_lhs => rw [← hn]
  rw [sum_range_add]
  have h : (∑ i ∈ range (N-j), (if i+j<N then u i else 0)) = ∑ i ∈ range (N-j), u i := by
    apply sum_congr rfl
    intro i hi
    simp [show i+j<N by have := mem_range.mp hi; omega]
  have t : (∑ i ∈ range (N-(N-j)), (if N-j+i+j<N then u (N-j+i) else 0)) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [show ¬(N-j+i+j<N) by omega]
  simp only [hn,h,t,add_zero]

theorem right_part (N j : ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ range N, if j ≤ i then u i else 0) = ∑ i ∈ range (N-j), u (i+j) := by
  by_cases hj : j≤N
  · have hn : j+(N-j)=N := by omega
    conv_lhs => rw [← hn]
    rw [sum_range_add]
    have e : (∑ i ∈ range j, (if j ≤ i then u i else 0)) = 0 := by
      apply sum_eq_zero
      intro i hi
      simp [show ¬ j ≤ i by exact Nat.not_le_of_lt (mem_range.mp hi)]
    rw [e,zero_add]
    apply sum_congr rfl
    intro i hi
    simp [Nat.add_comm j i]
  · have z : N-j=0 := by omega
    rw [z,sum_range_zero]
    apply sum_eq_zero
    intro i hi
    simp [show ¬ j ≤ i by have := mem_range.mp hi; omega]

theorem touches (N j : ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ range (N-j), (u i+u (i+j))) = ∑ i ∈ range N, degree N j i*u i := by
  rw [sum_add_distrib,← left_part,← right_part,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  unfold degree
  split_ifs <;> ring

theorem expand (N j : ℕ) (m : ℝ) (u : ℕ → ℝ) :
    lag N j (fun i => m+u i) (fun i => m+u i) =
      ((N-j:ℕ):ℝ)*m^2+m*(∑ i ∈ range N, degree N j i*u i)+lag N j u u := by
  unfold lag
  calc (∑ i ∈ range (N-j), (m+u i)*(m+u (i+j))) =
      ∑ i ∈ range (N-j), (m^2 + m*(u i+u (i+j)) + u i*u (i+j)) := by
        apply sum_congr rfl
        intro i hi
        ring
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,touches]
      simp

end Green42WindowCorrelationSums
