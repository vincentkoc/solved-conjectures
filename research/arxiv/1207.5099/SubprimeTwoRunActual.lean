import SubprimeTwoRunPrimeStep
import SubprimeTwoRunLabels

/-! Reading a run signature from consecutive applications of the original subprime step. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

def used (P : ℕ × ℕ) : ℕ := divisor (P.1 + P.2)

structure ActualRun (P Q : ℕ × ℕ) (n p q : ℕ) : Prop where
  positive : PositiveState P
  length_pos : 0 < n
  first_divisor : used P = p
  second_divisor : used (step P) = q
  first_allowed : nodeDivisor p
  second_allowed : nodeDivisor q
  averaged : ∀ i < n, used ((step^[i+2]) P) = 2
  endpoint : (step^[n+2]) P = Q

theorem ActualRun.target_positive {P Q : ℕ × ℕ} {n p q : ℕ} (h : ActualRun P Q n p q) :
    PositiveState Q := h.endpoint ▸ iterate_positive P h.positive (n+2)

theorem used_times_next (P : ℕ × ℕ) (h : PositiveState P) :
    used P * (step P).2 = P.1+P.2 := by
  obtain ⟨h₁,h₂⟩ := h
  exact divisor_mul (by omega)

theorem used_one_prime (P : ℕ × ℕ) (h : PositiveState P) (hd : used P = 1) :
    (P.1+P.2).Prime := by
  obtain ⟨h₁,h₂⟩ := h
  by_contra hn
  have hm := (Nat.minFac_prime (show P.1+P.2 ≠ 1 by omega)).two_le
  simp only [used,divisor,if_neg hn] at hd
  omega

theorem lift_actual_positive (P : ℕ × ℕ) (h : PositiveState P) :
    liftPair (step P) = node (1/(used P:ℚ)) (liftPair P) := by
  obtain ⟨h₁,h₂⟩ := h
  exact actual_step (by omega)

theorem lift_run {P Q : ℕ × ℕ} {n p q : ℕ} (h : ActualRun P Q n p q) :
    liftPair Q = (block ((-1/2)^n) (1/(p:ℚ)) (1/(q:ℚ))).apply (liftPair P) := by
  have hp : PositiveState (step P) := iterate_positive P h.positive 1
  have hnode : liftPair ((step^[2]) P) = node (1/(q:ℚ)) (node (1/(p:ℚ)) (liftPair P)) := by
    change liftPair (step (step P)) = _
    rw [lift_actual_positive _ hp,h.second_divisor,lift_actual_positive _ h.positive,h.first_divisor]
  have hit (j : ℕ) (hj : j ≤ n) :
      liftPair ((step^[j+2]) P) = ((node (1/2))^[j]) (liftPair ((step^[2]) P)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show j+1+2 = (j+2)+1 by omega,Function.iterate_succ_apply']
      rw [lift_actual_positive _ (iterate_positive _ h.positive _),h.averaged _ (by omega)]
      rw [Function.iterate_succ_apply' (node (1/2)) j,ih (by omega)]
      rfl
  rw [← h.endpoint,hit n le_rfl,average_iterate,hnode,block_apply]

theorem original_return {P Q : ℕ × ℕ} {a : Tags} (h : ActualRun P Q a.t a.p a.q)
    (h' : ActualRun Q P a.s a.u a.v) :
    (step^[a.t+a.s+4]) P = P := by
  rw [show a.t+a.s+4 = (a.s+2)+(a.t+2) by omega,Function.iterate_add_apply,h.endpoint,h'.endpoint]

theorem rational_return {P Q : ℕ × ℕ} {n m p q u v : ℕ} (h : ActualRun P Q n p q)
    (h' : ActualRun Q P m u v) :
    ((block ((-1/2)^m) (1/(u:ℚ)) (1/(v:ℚ))).comp
      (block ((-1/2)^n) (1/(p:ℚ)) (1/(q:ℚ)))).apply (liftPair P) = liftPair P := by
  rw [LinearPair.comp_apply,← lift_run h,← lift_run h']

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.lift_run
#print axioms Arxiv.«1207.5099».TwoRun.original_return
#print axioms Arxiv.«1207.5099».TwoRun.rational_return
