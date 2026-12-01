import Mathlib

/-! # Fair adaptive edge queries and a uniform exponential budget -/

open Real

namespace Green91FairTranscriptBudget

inductive Tree (Edge Output : Type*) where
  | leaf (out : Output)
  | ask (e : Edge) (no yes : Tree Edge Output)

variable {Edge Output : Type*}

def depth : Tree Edge Output → ℕ
  | .leaf _ => 0
  | .ask _ no yes => max (depth no) (depth yes)+1

def bit (answer : Bool) : ℝ := if answer then 1 else -1

noncomputable def avg (T : Tree Edge Output) (F : List (Edge × Bool) → Output → ℝ)
    (h : List (Edge × Bool)) : ℝ := match T with
  | .leaf out => F h out
  | .ask e no yes => (avg no F ((e,false)::h) + avg yes F ((e,true)::h))/2

noncomputable def score (c : Edge → ℝ) (h : List (Edge × Bool)) :=
  (h.map (fun z => c z.1 * bit z.2)).sum

theorem fair_step (x : ℝ) : (Real.exp (-x)+Real.exp x)/2 ≤ Real.exp (x^2/2) := by
  simpa [Real.cosh_eq,add_comm] using Real.cosh_le_exp_half_sq x

theorem mgf (T : Tree Edge Output) (c : Edge → ℝ) (hc : ∀ e, |c e|≤2) (t : ℝ)
    (h : List (Edge × Bool)) :
    avg T (fun path _ => Real.exp (t*score c path)) h ≤
      Real.exp (t*score c h + 2*(depth T : ℝ)*t^2) := by
  induction T generalizing h with
  | leaf => simp [avg,depth]
  | ask e no yes hn hy =>
    let M : ℝ := (max (depth no) (depth yes) : ℕ)
    have h₀ : (depth no:ℝ) ≤ M := by dsimp [M]; exact_mod_cast le_max_left (depth no) (depth yes)
    have h₁ : (depth yes:ℝ) ≤ M := by dsimp [M]; exact_mod_cast le_max_right (depth no) (depth yes)
    let R := t*score c h + 2*M*t^2
    have hn' : avg no (fun l _ => Real.exp (t*score c l)) ((e,false)::h) ≤ Real.exp (R-t*c e) := by
      apply (hn _).trans (Real.exp_le_exp.mpr ?_)
      rw [show score c ((e,false)::h) = -c e+score c h by simp [score,bit]]
      dsimp only [R]
      nlinarith only [mul_nonneg (sub_nonneg.2 h₀) (sq_nonneg t)]
    have hy' : avg yes (fun l _ => Real.exp (t*score c l)) ((e,true)::h) ≤ Real.exp (R+t*c e) := by
      apply (hy _).trans (Real.exp_le_exp.mpr ?_)
      rw [show score c ((e,true)::h) = c e+score c h by simp [score,bit]]
      dsimp only [R]
      nlinarith only [mul_nonneg (sub_nonneg.2 h₁) (sq_nonneg t)]
    have he := abs_le.1 (hc e)
    have hplus : 0≤2+c e := by linarith [he.1]
    have hsq : (c e)^2≤4 := by nlinarith only [mul_nonneg (sub_nonneg.2 he.2) hplus]
    have hf := fair_step (t*c e)
    calc
      _ ≤ (Real.exp (R-t*c e)+Real.exp (R+t*c e))/2 := by
        dsimp only [avg]
        linarith
      _ = Real.exp R*((Real.exp (-(t*c e))+Real.exp (t*c e))/2) := by
        rw [sub_eq_add_neg,Real.exp_add R (-(t*c e)),Real.exp_add R (t*c e)]
        ring
      _ ≤ Real.exp R * Real.exp ((t*c e)^2/2) := mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add,Real.exp_le_exp]
        simp only [depth,Nat.cast_add,Nat.cast_one]
        change R+(t*c e)^2/2 ≤ t*score c h+2*(M+1)*t^2
        dsimp [R]
        nlinarith [mul_nonneg (sub_nonneg.2 hsq) (sq_nonneg t)]

#print axioms mgf
end Green91FairTranscriptBudget
