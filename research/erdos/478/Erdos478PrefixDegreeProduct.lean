import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Square-separated positive degrees grow faster than the product of all
earlier degrees. This works at every prefix of any selected subsequence. -/
namespace Erdos478.AffineEndpointSets
open Finset
noncomputable section

theorem degree_prefix {s : ℕ} (k : Fin (s+1) → ℕ) (large : ∀ i,1<k i)
    (square : ∀ i j,i<j → (k i)^2<k j) (m : Fin (s+1)) :
    (∏ i : Fin s,if i.castSucc < m then k i.castSucc else 1)<k m := by
  induction m using Fin.induction with
  | zero => simpa using large 0
  | succ j ih =>
    have step (i : Fin s) : (if i.castSucc<j.succ then k i.castSucc else 1)=
        (if i.castSucc<j.castSucc then k i.castSucc else 1)*(if i=j then k i.castSucc else 1) := by
      rcases lt_trichotomy i j with lt|rfl|gt
      · have h : i.castSucc<j.succ := lt_trans (Fin.castSucc_lt_castSucc_iff.mpr lt) Fin.castSucc_lt_succ
        simp [h,lt,lt.ne]
      · simp
      · have h : ¬i.castSucc<j.succ := by change ¬i.val<j.val+1;exact Nat.not_lt_of_ge gt
        simp [h,gt.asymm,gt.ne']
    calc
      _=(∏ i : Fin s,if i.castSucc<j.castSucc then k i.castSucc else 1)*k j.castSucc := by
        rw [prod_congr rfl (fun i _ => step i),prod_mul_distrib];simp
      _≤(k j.castSucc)^2 := by rw [pow_two];exact Nat.mul_le_mul_right _ ih.le
      _<_ := square _ _ Fin.castSucc_lt_succ

#print axioms degree_prefix
end
end Erdos478.AffineEndpointSets
