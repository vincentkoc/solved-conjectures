import HosoyaSplitExceptionalPrimes

/-! Pointwise Möbius inversion for the finite prime-power tests of a split conductor. -/

namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Finset
open scoped Classical
noncomputable section

def sign {k : ℕ} : State k → ℝ
  | none => 1
  | some (_,b) => if b then -1 else 1

def passes (p k U V : ℕ) := ∀ e ≤ k, p^e ∣ U → p^e ∣ V

private theorem descend {p e t x : ℕ} (h : e≤t) (d : p^t∣x) : p^e∣x :=
  dvd_trans (pow_dvd_pow p h) d

theorem pointwise_inversion (p k U V : ℕ) :
    (∑ s : State k, if p^longExp s∣U ∧ p^shortExp s∣V then sign s else 0) =
      if passes p k U V then 1 else 0 := by
  classical
  let term (t : ℕ) : ℝ := (if p^(t+1)∣U ∧ p^(t+1)∣V then 1 else 0)-
    (if p^(t+1)∣U ∧ p^t∣V then 1 else 0)
  have rewriteSum (r : ℕ) : (∑ s : State r, if p^longExp s∣U ∧ p^shortExp s∣V then sign s else 0)=
      1+∑ t ∈ range r, term t := by
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    simp only [longExp,shortExp,sign,pow_zero,one_dvd,true_and,if_true,Fintype.sum_bool,
      Bool.false_eq_true,if_false]
    congr 1
    rw [←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro t _
    dsimp [term]
    split_ifs <;> norm_num
  rw [rewriteSum]
  induction k with
  | zero => simp [passes]
  | succ k ih =>
    rw [sum_range_succ,←add_assoc,ih]
    have pass : passes p (k+1) U V ↔ passes p k U V ∧ (p^(k+1)∣U → p^(k+1)∣V) := by
      constructor
      · intro all; exact ⟨fun e he => all e (by omega),all _ le_rfl⟩
      · rintro ⟨all,last⟩ e le he
        rcases Nat.lt_or_eq_of_le le with lt|rfl
        · exact all e (by omega) he
        · exact last he
    rw [pass]
    by_cases prev : passes p k U V
    · by_cases u : p^(k+1)∣U
      · have vk := prev k le_rfl (descend (Nat.le_succ k) u)
        by_cases v : p^(k+1)∣V <;> simp [term,prev,u,v,vk]
      · simp [term,prev,u]
    · have vk : ¬p^k∣V := fun d => prev (fun _ he _ => descend he d)
      have v : ¬p^(k+1)∣V := fun d => vk (descend (Nat.le_succ k) d)
      simp [term,prev,v,vk]

#print axioms pointwise_inversion
end
end Arxiv.«2211.10788».HosoyaSplitDensity
