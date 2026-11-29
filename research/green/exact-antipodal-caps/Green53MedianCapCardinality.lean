import Green53DisjointAntipodalCaps

/-! # Exactly how many differences are missing at the median -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53ExactMedianCaps
open scoped Classical

theorem median_count {K n : ℕ} {b : Fin K → Frame n} (good : exact_caps b)
    (c : Fin K → Cube n) (T : Finset (Cube n)) (small : 2*T.card<2^(n/4)) :
    (omitted b c (n/2) T).card=if n%2=0 then K*(n+1) else K := by
  rw [omitted_count good c _ (Nat.le_add_right ..) T small]
  split_ifs with even
  · rw [show 2*(n/2+1)-n=2 by omega]
    simp [sum_range_succ,Nat.add_comm]
  · rw [show 2*(n/2+1)-n=1 by omega]
    simp

theorem submedian_count {K n R : ℕ} {b : Fin K → Frame n} (good : exact_caps b)
    (c : Fin K → Cube n) (rad : R<n/2) (T : Finset (Cube n)) (small : 2*T.card<2^(n/4)) :
    (omitted b c R T).card=0 := by
  rw [omitted_count good c R (rad.le.trans (Nat.le_add_right ..)) T small,show 2*(R+1)-n=0 by omega]
  simp

end Green53ExactMedianCaps

#print axioms Green53ExactMedianCaps.median_count
#print axioms Green53ExactMedianCaps.submedian_count
