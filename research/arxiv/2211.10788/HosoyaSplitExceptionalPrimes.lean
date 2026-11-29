import HosoyaSplitConductorWeights

/-! Corrections at two, five and eleven in the split Lagarias degree sum. -/

namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Finset OddHosoyaAction
noncomputable section

abbrev State (k : ℕ) := Option (Fin k × Bool)

def longExp {k : ℕ} : State k → ℕ
  | none => 0
  | some (t,_) => t.val+1

def shortExp {k : ℕ} : State k → ℕ
  | none => 0
  | some (t,omitLast) => if omitLast then t.val else t.val+1

def weight {k : ℕ} (p : ℕ) : State k → ℝ
  | none => 1
  | some (t,b) => levelWeight p t b

theorem sum_states {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∑ s : State k, weight p s=1-truncMass p k := by
  classical
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [weight,Fintype.sum_bool]
  simp_rw [add_comm (levelWeight p _ true)]
  rw [←local_box hp k]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun t => levelWeight p t false + levelWeight p t true) k

theorem ramified_odd_sum {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ s : State k, (if 0<longExp s then 2 else 1)*weight p s)=2*(1-truncMass p k)-1 := by
  classical
  rw [←sum_states hp]
  rw [Fintype.sum_option,Fintype.sum_option]
  change 1*1+(∑ s : Fin k × Bool, (2:ℝ)*weight p (some s))=2*(1+∑ s : Fin k × Bool, weight p (some s))-1
  rw [←mul_sum]
  ring

private theorem zero_short {k : ℕ} {s : State (k+1)} :
    shortExp s=0 ↔ s=none ∨ s=some (0,true) := by
  rcases s with _|⟨t,b⟩
  · simp [shortExp]
  · cases b
    · simp [shortExp]
    · change t.val=0 ↔ _
      constructor
      · intro h; right; rw [show t=0 from Fin.ext h]
      · rintro (h|h)
        · cases h
        · cases h; rfl

private theorem unit_even {k : ℕ} {s : State (k+1)} (h : 0<shortExp s) :
    longExp s<2 ↔ s=some (0,false) := by
  rcases s with _|⟨t,b⟩
  · simp [shortExp] at h
  · cases b
    · change t.val+1<2 ↔ _
      constructor
      · intro ht; rw [show t=0 from Fin.ext (show t.val=0 by omega)]
      · intro he; cases he; norm_num
    · simp [longExp,shortExp] at h ⊢
      omega

theorem dyadic_odd_short (k : ℕ) :
    (∑ s : State (k+1), if shortExp s=0 then weight 2 s else 0) = 1/2 := by
  classical
  have id (s : State (k+1)) : (if shortExp s=0 then weight 2 s else 0)=
      (if s=none then 1 else 0)+(if s=some (0,true) then -(1/2:ℝ) else 0) := by
    by_cases h : s=none
    · subst s; simp [weight,shortExp]
    by_cases t : s=some (0,true)
    · subst s; norm_num [weight,shortExp,levelWeight,h]
    · simp [zero_short,h,t]
  simp_rw [id]
  rw [sum_add_distrib]
  simp
  norm_num

theorem dyadic_even_short (k : ℕ) :
    (∑ s : State (k+1), if 0<shortExp s then
      (if 2≤longExp s then 2 else 1)*weight 2 s else 0)=2*(1-truncMass 2 (k+1))-5/4 := by
  classical
  have id (s : State (k+1)) :
      (if 0<shortExp s then (if 2≤longExp s then 2 else 1)*weight 2 s else 0)=
      2*weight 2 s-2*(if shortExp s=0 then weight 2 s else 0)-
      (if s=some (0,false) then (1/4:ℝ) else 0) := by
    by_cases z : shortExp s=0
    · have ne : s≠some (0,false) := by rintro rfl; simp [shortExp] at z
      simp [z,ne]
    have h : 0<shortExp s := Nat.pos_of_ne_zero z
    by_cases sm : 2≤longExp s
    · have ne : s≠some (0,false) := by rintro rfl; simp [longExp] at sm
      simp [h,z,sm,ne]
    · have eq := (unit_even h).mp (by omega : longExp s<2)
      subst s
      norm_num [shortExp,longExp,weight,levelWeight]
  simp_rw [id]
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,dyadic_odd_short,sum_states Nat.prime_two]
  simp
  ring

#print axioms sum_states
#print axioms dyadic_even_short
#print axioms ramified_odd_sum
end
end Arxiv.«2211.10788».HosoyaSplitDensity
