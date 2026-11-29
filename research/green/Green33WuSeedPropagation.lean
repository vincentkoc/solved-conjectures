import Green33BinaryColoredBudgets

/-! Wu's seed propagates at every half-dimension t≥14. The finite list
initializes a dyadic induction; each lift is checked by the same recurrence. -/

namespace Green33BinaryDirections

def Ready (t : ℕ) : Prop := ∃ c, Budget t c ∧ c≤2^(t-1)+1

private def schedule (t c target : ℕ) : List ℕ → Bool
  | [] => decide (t=target ∧ c≤2^(t-1)+1)
  | m::rest => decide (0 < m ∧ c≤2^m+1 ∧ m ≤ t) && schedule (t+m) (c+(2^m+1)) target rest

private theorem run_schedule {t c n : ℕ} (h : Budget t c) (ms : List ℕ)
    (ok : schedule t c n ms=true) : Ready n := by
  induction ms generalizing t c with
  | nil =>
    obtain ⟨rfl,small⟩ := of_decide_eq_true ok
    exact ⟨c,h,small⟩
  | cons m tail ih =>
    obtain ⟨step,next⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨pos,small,cap⟩ := of_decide_eq_true step
    exact ih (grow_budget h pos small cap) next

private def start : ℕ → List ℕ
  | 14 => [4,5]
  | 15 => [4,6]
  | 16 => [5,6]
  | 17 => [5,7]
  | 18 => [5,8]
  | 19 => [5,9]
  | 20 => [4,5,6]
  | 21 => [4,5,7]
  | 22 => [4,6,7]
  | 23 => [5,6,7]
  | 24 => [5,6,8]
  | 25 => [5,7,8]
  | 26 => [5,7,9]
  | 27 => [4,5,6,7]
  | _ => []

private theorem start_ok : ∀ j : Fin 14,schedule 5 11 (14+j.val) (start (14+j.val))=true := by
  decide +kernel

theorem all_ready (t : ℕ) (ht : 14 ≤ t) : Ready t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases small : t<28
    · let j : Fin 14 := ⟨t-14,by omega⟩
      have eq : 14+j.val=t := by dsimp [j];omega
      exact eq ▸ run_schedule initial _ (start_ok j)
    let m := t/2
    let b := t-m
    have pair : b+m=t := by dsimp [b,m];omega
    have b0 : 14≤b := by dsimp [b,m];omega
    have bt : b<t := by dsimp [b,m];omega
    have m0 : 0 < m := by dsimp [m];omega
    have cap : m ≤ b := by dsimp [b,m];omega
    obtain ⟨c,hc,low⟩ := ih b bt b0
    have enough : c≤2^m+1 := low.trans (Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide) (show b-1 ≤ m by dsimp [b,m];omega)) 1)
    have step := grow_budget hc m0 enough cap
    rw [pair] at step
    have large : 2^(m+2)≤2^(t-1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at large
    have powpos : 0<2^m := by positivity
    exact ⟨_,step,by norm_num at large;omega⟩

end Green33BinaryDirections

#print axioms Green33BinaryDirections.all_ready
