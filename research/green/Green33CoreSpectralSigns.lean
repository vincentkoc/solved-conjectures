import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Quantitative sign expansion for a finite family of real character sums. -/
namespace Green33CoreSpectrum
open Finset
variable {I : Type*} [Fintype I] [Nonempty I]

/-- With error bound B and scale at least B+2, a sign pattern determines each coefficient to inverse-scale accuracy. -/
theorem sign_expansion_bounded (f:I→I) (x:I→ℝ) (s B:ℝ) (nn:0≤B) (big:B+2≤s)
    (law:∀ i,|x i^2+x (f i)-s^2|≤B) :
    ∃ σ:I→ℝ,(∀ i,σ i=1 ∨ σ i= -1) ∧
      ∀ i, |x i-σ i*s+σ i*σ (f i)/2|≤((B+2)/2)/s := by
  classical
  obtain ⟨i,_,top⟩:=exists_max_image univ (fun j=>(abs (x j))) univ_nonempty
  have cap:(abs (x i))≤s+1 := by
    by_contra! bad
    have cur:(abs (x (f i)))≤(abs (x i)) := top _ (mem_univ _)
    have low: -(abs (x i))≤x (f i) := (neg_le_neg cur).trans (neg_abs_le _)
    have quad:=(abs_le.mp (law i)).2
    have boost:=mul_pos (show 0<(abs (x i))-(s+1) by linarith only [bad])
      (show 0<(abs (x i))+(s+1)-1 by linarith only [big,nn,bad])
    nlinarith only [boost,quad,low,sq_abs (x i),big]
  have ub (j:I):(abs (x j))≤s+1 := (top _ (mem_univ _)).trans cap
  have lb (j:I):s-1≤(abs (x j)) := by
    by_contra! bad
    have boost:=mul_pos (show 0<s-1-(abs (x j)) by linarith only [bad])
      (show 0<s-1+(abs (x j)) by linarith only [big,nn,abs_nonneg (x j)])
    have high: x (f j)≤s+1 := (le_abs_self _).trans (ub _)
    have quad:=(abs_le.mp (law j)).1
    nlinarith only [boost,high,quad,sq_abs (x j),big]
  let σ (j:I):ℝ := if 0≤x j then 1 else -1
  have sign (j:I):σ j=1 ∨ σ j= -1 := by dsimp only [σ];split <;> simp
  have rep (j:I):x j=σ j*(abs (x j)) := by
    dsimp only [σ]
    split_ifs with pos
    · rw [abs_of_nonneg pos,one_mul]
    · rw [abs_of_neg (lt_of_not_ge pos)];ring
  let v (j:I):=(abs (x j))-s
  have vr (j:I):|v j|≤1 := abs_le.mpr ⟨by dsimp [v];linarith only [lb j],by dsimp [v];linarith only [ub j]⟩
  have corr (j:I):|x j-σ j*s|≤1 := by
    rw [rep j,←mul_sub,abs_mul]
    rcases sign j with h|h <;> rw [h] <;> simpa using vr j
  refine ⟨σ,sign,fun j=>?_⟩
  have small:=sq_le_sq' (abs_le.mp (vr j)).1 (abs_le.mp (vr j)).2
  have bot:0≤(v j)^2 := sq_nonneg _
  have l:=abs_le.mp (law j)
  have e:=abs_le.mp (corr (f j))
  have eq:(x j)^2=(v j+s)^2 := by dsimp only [v];rw [sub_add_cancel,sq_abs]
  have z:|2*s*v j+σ (f j)*s|≤B+2 := by
    apply abs_le.mpr;constructor <;> nlinarith only [eq,l.1,l.2,e.1,e.2,small,bot]
  have sp:0<s := by linarith only [big,nn]
  apply (le_div_iff₀ sp).mpr
  rw [show abs (x j-σ j*s+σ j*σ (f j)/2)*s=abs ((x j-σ j*s+σ j*σ (f j)/2)*s) by rw [abs_mul,abs_of_pos sp]]
  have ex:(x j-σ j*s+σ j*σ (f j)/2)*s=σ j/2*(2*s*v j+σ (f j)*s) := by
    rw [rep j];dsimp only [v];ring
  rw [ex,abs_mul]
  rcases sign j with h|h <;> rw [h] <;> norm_num <;> linarith only [z]

/-- If x_i²+x_{f(i)} differs from s² by at most 40, the magnitudes are
within one of s, and the signs specify the next term to error at most 21/s. -/
theorem sign_expansion (f:I→I) (x:I→ℝ) (s:ℝ) (big:42≤s)
    (law:∀ i,|x i^2+x (f i)-s^2|≤40) :
    ∃ σ:I→ℝ,(∀ i,σ i=1 ∨ σ i= -1) ∧
      ∀ i, |x i-σ i*s+σ i*σ (f i)/2|≤21/s := by
  have h:=sign_expansion_bounded f x s 40 (by norm_num) (by linarith only [big]) law
  norm_num at h
  exact h

#print axioms sign_expansion_bounded
#print axioms sign_expansion
end Green33CoreSpectrum
