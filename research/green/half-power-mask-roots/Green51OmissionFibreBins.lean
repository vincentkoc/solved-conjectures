import Green51DyadicFibreBank

/-! # Covering projection labels according to the size of their omission fibres -/

open scoped Pointwise

open Finset
open scoped Classical BigOperators

namespace Green51SharedLines

variable {Q V : Type*} [AddCommGroup Q] [DecidableEq Q] [Fintype Q] [DecidableEq V]

def bin (D : Finset (Q × V)) (Y : Finset Q) (b e : ℕ) : Finset Q :=
  Y.filter fun j => if e ≤ b then mass D j ≤ 2^b else mass D j ≤ 2^e ∧ 2^e ≤ 2*mass D j

theorem bin_cover (D : Finset (Q × V)) (Y : Finset Q) {j : Q} (mem : j ∈ Y) (b M : ℕ)
    (bound : mass D j ≤ 2^M) : ∃ e ≤ M, j ∈ bin D Y b e := by
  induction M with
  | zero =>
    have cap : mass D j ≤ 2^b := bound.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.zero_le b))
    exact ⟨0,by decide,mem_filter.mpr ⟨mem,by simpa only [if_pos (Nat.zero_le b)] using cap⟩⟩
  | succ M ih =>
    by_cases low : mass D j ≤ 2^M
    · obtain ⟨e,le,hit⟩ := ih low
      exact ⟨e,Nat.le_succ_of_le le,hit⟩
    · refine ⟨M+1,le_rfl,mem_filter.mpr ⟨mem,?_⟩⟩
      by_cases small : M+1 ≤ b
      · simpa only [if_pos small] using bound.trans (Nat.pow_le_pow_right (by decide : 0 < 2) small)
      · rw [if_neg small]
        exact ⟨bound,by rw [pow_succ];omega⟩

theorem bin_bound (D : Finset (Q × V)) (Y : Finset Q) {b e : ℕ} {j : Q}
    (mem : j ∈ bin D Y b e) : mass D j ≤ 2^(max b e) := by
  obtain ⟨_,info⟩ := mem_filter.mp mem
  by_cases small : e ≤ b
  · simpa only [if_pos small,max_eq_left small] using info
  · rw [if_neg small] at info
    simpa only [max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge small))] using info.1

theorem bin_budget (D : Finset (Q × V)) (Y : Finset Q) {b e : ℕ} (large : b < e) :
    (bin D Y b e).card * 2^e ≤ 2*D.card := by
  let S := bin D Y b e
  have each (i : Q) (hi : i ∈ S) : 2^e ≤ 2*mass D i := by
    have h := (mem_filter.mp hi).2
    rw [if_neg (Nat.not_le.mpr large)] at h
    exact h.2
  have sum : ∑ i ∈ S,mass D i ≤ D.card :=
    (sum_card_fiberwise_eq_card_filter D S Prod.fst).le.trans (card_filter_le ..)
  calc
    S.card * 2^e = ∑ _i ∈ S,2^e := by simp
    _ ≤ ∑ i ∈ S,2*mass D i := sum_le_sum each
    _ = 2*∑ i ∈ S,mass D i := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left 2 sum

end Green51SharedLines

#print axioms Green51SharedLines.bin_cover
#print axioms Green51SharedLines.bin_bound
#print axioms Green51SharedLines.bin_budget
