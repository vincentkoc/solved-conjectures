import Green53PhysicalCosetDimensions
import Green53CapAffineWindows

/-! # Exact dimensions for one, two, five and six bases -/

open scoped Pointwise

open Finset Green53BasisHoles Green53ExactMedianCaps
namespace Green53MedianAffineBlocking
open scoped Classical
local notation "F" => ZMod 2

theorem one_basis_upper {K n : ℕ} (positive : 0<K) (even : n%2=0) (len : 2≤n)
    {b : Fin K → Frame n} (good : exact_caps b) (c : Fin K → Cube n) (T : Finset (Cube n))
    (small : 2*T.card<2^(n/4)) : double_dimension b c T≤n-2 := by
  unfold double_dimension maxCosetDim
  apply csSup_le
  · exact ⟨0,⊥,by simp,by simp⟩
  rintro _ ⟨S,inside,rfl⟩
  by_cases empty : S=⊥
  · rw [empty,AffineSubspace.direction_bot]; simp
  have h := (affine_window good c (n/2) (Nat.le_add_right ..) (by omega) T small).2
    ⟨0,positive⟩ S ((AffineSubspace.nonempty_iff_ne_bot S).mpr empty) inside
  have two : 2*(n/2+1)-n=2 := by omega
  rw [two] at h
  exact Nat.le_sub_of_add_le h

theorem small_even {K n : ℕ} (positive : 0<K) (few : K≤2) (len : 6≤n) (even : n%2=0)
    {b : Fin K → Frame n} (good : exact_caps b) (c : Fin K → Cube n) (T : Finset (Cube n))
    (small : 2*T.card<2^(n/4)) : double_dimension b c T=n-2 := by
  apply le_antisymm (one_basis_upper positive even (by omega) good c T small)
  apply sparse_dimension even (by omega) _ good c T small
  have size := Nat.mul_le_mul_right (n+1) few
  norm_num
  omega

theorem five_even {K n : ℕ} (few : K≤6) (len : 24≤n) (even : n%2=0)
    {b : Fin K → Frame n} (good : exact_caps b) (full : all_columns b 2)
    (c : Fin K → Cube n) (T : Finset (Cube n)) (small : 2*T.card<2^(n/4)) :
    double_dimension b c T=n-3 := by
  apply le_antisymm (even_blocked_dimension even (by omega) full c T)
  apply sparse_dimension even (by omega) _ good c T small
  have size := Nat.mul_le_mul_right (n+1) few
  norm_num
  omega

theorem odd_or_five {K n : ℕ} (which : K=5 ∨ K=6) (len : 24≤n) {b : Fin K → Frame n}
    (good : exact_caps b ∧ all_columns b 2) (c : Fin K → Cube n) (T : Finset (Cube n))
    (small : 2*T.card<2^(n/4)) :
    double_dimension b c T=if n%2=0 then n-3 else n-1 := by
  split_ifs with even
  · exact five_even (by omega) len even good.1 good.2 c T small
  · exact odd_dimension (by omega) (by omega) (by omega) good.1 c T small

end Green53MedianAffineBlocking

#print axioms Green53MedianAffineBlocking.one_basis_upper
#print axioms Green53MedianAffineBlocking.small_even
#print axioms Green53MedianAffineBlocking.five_even
#print axioms Green53MedianAffineBlocking.odd_or_five
