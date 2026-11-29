import Erdos478FactorialEndCoordinates

/-! # Sizes of the determinants controlling collisions between factorial ends -/
namespace Erdos478.EndWindows
open Finset

theorem size_pos (i : ℕ) : 0<size i := Nat.factorial_pos _
theorem size_le {i H : ℕ} (h : i+1≤H) : size i≤H.factorial := Nat.factorial_le h

theorem det_swap (x y : Label) : det y x= -det x y := by unfold det;ring

private theorem bound_mixed (i j H : ℕ) (hi : i+1≤H) (hj : j+1≤H) :
    (det (false,i) (true,j)).natAbs≤H.factorial^2+1 := by
  have h := Int.natAbs_sub_le ((size i:ℤ)*size j) (sign j)
  simp only [Int.natAbs_mul,Int.natAbs_natCast,sign_abs] at h
  simp only [det,num,den,Bool.false_eq_true,if_false,if_true,Nat.cast_one,mul_one]
  exact h.trans (Nat.add_le_add_right (by simpa only [pow_two] using Nat.mul_le_mul (size_le hi) (size_le hj)) _)

theorem det_bound (x y : Label) (H : ℕ) (hx : x∈marks H) (hy : y∈marks H) :
    (det x y).natAbs≤H.factorial^2+1 := by
  obtain ⟨b,i⟩ := x
  obtain ⟨a,j⟩ := y
  have hi : i+1≤H := mem_marks.mp hx
  have hj : j+1≤H := mem_marks.mp hy
  have hi' := size_le hi
  have hj' := size_le hj
  have hh : 2*H.factorial≤H.factorial^2+1 := by
    obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.factorial_pos H).ne'
    rw [hq]
    nlinarith
  cases b <;> cases a
  · have h := Int.natAbs_sub_le (size i:ℤ) (size j)
    simp only [Int.natAbs_natCast] at h
    simpa only [det,num,den,Bool.false_eq_true,if_false,Nat.cast_one,mul_one] using
      h.trans (show size i+size j≤H.factorial^2+1 by omega)
  · exact bound_mixed i j H hi hj
  · rw [det_swap,Int.natAbs_neg]; exact bound_mixed j i H hj hi
  · have h := Int.natAbs_sub_le (sign i*(size j:ℤ)) (sign j*(size i:ℤ))
    simp only [Int.natAbs_mul,Int.natAbs_natCast,sign_abs,one_mul] at h
    exact h.trans (show size j+size i≤H.factorial^2+1 by omega)

def radius (x y : Label) := max (depth x) (depth y)

theorem det_size (x y : Label) : (det x y).natAbs≤(2*radius x y)^(2*radius x y) := by
  let r := radius x y
  have hr : 0<r := (show 0<depth x from Nat.succ_pos _).trans_le (le_max_left ..)
  have a := det_bound x y r (mem_marks.mpr (le_max_left ..)) (mem_marks.mpr (le_max_right ..))
  have pos : 1≤r^r := Nat.one_le_pow _ _ hr
  have le : r.factorial^2≤(r^r)^2 := Nat.pow_le_pow_left (Nat.factorial_le_pow r) _
  have p2 : 2≤2^(2*r) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤2*r by omega)
  have sq : 1≤(r^r)^2 := Nat.one_le_pow 2 _ pos
  calc
    _≤r.factorial^2+1 := a
    _≤2*(r^r)^2 := by omega
    _≤(2^(2*r))*(r^r)^2 := Nat.mul_le_mul_right _ p2
    _=(2*r)^(2*r) := by rw [Nat.mul_pow,←pow_mul,Nat.mul_comm r 2]

#print axioms det_bound
#print axioms det_size
end Erdos478.EndWindows
