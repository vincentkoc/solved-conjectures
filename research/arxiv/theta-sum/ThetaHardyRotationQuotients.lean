import ThetaHardyRotationPeeling

/-! A discrepancy certificate with logarithmic length, product at most N, and an approximant for each quotient. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyRotationQuotients
open ThetaHardyRotationBlock ThetaHardyRotationPeeling

def occurs (α : ℝ) (N k : ℕ) : Prop :=
  0<k ∧ ∃ m : ℕ,0< m ∧ m≤N ∧ ∃ q : ℚ,approximates α m q ∧ k=m/q.den

theorem certificate (α x : ℝ) (N : ℕ) : ∃ ks : List ℕ,
    |block α x N|≤6*(ks.sum:ℤ) ∧ ks.prod≤ max 1 N ∧ 2^ks.length≤ max 1 (2*N) ∧
    ∀ k∈ks,occurs α N k := by
  induction N using Nat.strong_induction_on generalizing x with
  | h N ih =>
    by_cases z : N=0
    · subst N;exact ⟨[],by simp [block]⟩
    have pos := Nat.pos_of_ne_zero z
    obtain ⟨q,w⟩ := exists_approx α pos
    let r := N%q.den
    let k := N/q.den
    obtain ⟨kp,lt,half,cost⟩ := budget q.den_pos w.1
    let y := x+(q.den*k:ℕ)*α
    obtain ⟨ks,mag,prod,len,each⟩ := ih r lt y
    refine ⟨k::ks,?_,?_,?_,?_⟩
    · have e := peel w x
      change |block α x N|≤6*(k:ℤ)+|block α y r| at e
      simp only [List.sum_cons,Nat.cast_add]
      linarith only [e,mag]
    · have h : max 1 r≤r+1 := by omega
      exact (Nat.mul_le_mul_left k (prod.trans h)).trans (cost.trans (le_max_right ..))
    · rw [List.length_cons,pow_succ]
      have le : max 1 (2*r)≤N := max_le pos half
      calc
        _ ≤ N*2 := Nat.mul_le_mul_right 2 (len.trans le)
        _ ≤ _ := (Nat.mul_comm ..).le.trans (le_max_right ..)
    · intro j hj
      rcases List.mem_cons.mp hj with e|old
      · subst j;exact ⟨kp,N,pos,le_rfl,q,w,rfl⟩
      · obtain ⟨jp,m,mp,mr,a,d,v⟩ := each j old
        exact ⟨jp,m,mp,mr.trans lt.le,a,d,v⟩

end Arxiv.«2501.03234».ThetaHardyRotationQuotients
#print axioms Arxiv.«2501.03234».ThetaHardyRotationQuotients.certificate
