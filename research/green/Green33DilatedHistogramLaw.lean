import Green33DilatedEnergyBudget
import Green33DilatedResidueBudget

/-! An elementary stability lemma recovers both atom counts from a residue
constraint and the first two moments. -/
namespace Green33DilatedProfile
open Finset
open scoped Classical

private def slack (r n:ℕ) : ℝ :=
  ((n:ℝ)-r)*((n:ℝ)-r-3)+(if n%3≠r then 4 else 0)

private theorem point_slack (r n:ℕ) (r1:r≤1) :
    (if n≠r ∧ n≠r+3 then (1:ℝ) else 0)≤slack r n ∧
    |(n:ℝ)-r-(if n=r+3 then 3 else 0)|≤slack r n := by
  by_cases big:r+4≤n
  · have real:(r:ℝ)+4≤n:=by exact_mod_cast big
    have prod:=mul_nonneg (show 0≤(n:ℝ)-r by linarith) (show 0≤(n:ℝ)-r-4 by linarith)
    simp only [slack,if_neg (show n≠r+3 by omega),if_pos (show n≠r ∧ n≠r+3 by omega),
      sub_zero,abs_of_nonneg (show 0≤(n:ℝ)-r by linarith)]
    split_ifs <;> constructor <;> nlinarith
  have bound:n≤4:=by omega
  interval_cases r <;> interval_cases n <;> norm_num [slack]

private theorem square_slack (r n:ℕ) (low:r≤1) :
    ((n:ℝ)-r-(if n=r+3 then 3 else 0))^2≤4*slack r n:=by
  by_cases big:r+4≤n
  · have real:(r:ℝ)+4≤n:=by exact_mod_cast big
    have p:=mul_nonneg (show 0≤(n:ℝ)-r by linarith) (show 0≤(n:ℝ)-r-4 by linarith)
    rw [if_neg (show n≠r+3 by omega),sub_zero,slack]
    split_ifs <;> nlinarith only [p]
  have hi:n≤4:=by omega
  interval_cases r <;> interval_cases n <;> norm_num [slack]

variable {I:Type} [Fintype I]

/-- The number of off-pattern values and the error in the upper atom's
reconstruction from the mean have the same finite certificate. -/
theorem histogram_certificate (f:I→ℕ) (r:ℕ) (low:r≤1) :
    let n:ℝ:=Fintype.card I
    let a:ℝ:=∑ z:I,(f z:ℝ)
    let b:ℝ:=∑ z:I,(f z:ℝ)^2
    let bad:ℝ:=(univ.filter (fun z=>f z%3≠r)).card
    let loss:=b-(2*r+3)*a+(r:ℝ)*(r+3)*n+4*bad
    ((univ.filter (fun z=>f z≠r ∧ f z≠r+3)).card:ℝ)≤loss ∧
      |a-r*n-3*((univ.filter (fun z=>f z=r+3)).card:ℝ)|≤loss ∧ (∀ z,r+3≤f z → ((f z:ℝ)-r-3)^2≤loss) ∧
      (∑ z:I,((f z:ℝ)-r-(if f z=r+3 then 3 else 0))^2)≤4*loss := by
  dsimp only
  have atom (p:I→Prop) [DecidablePred p]: (∑ z:I,if p z then (1:ℝ) else 0)=(univ.filter p).card:=by
    rw [←sum_filter];simp
  have atom' (p:I→Prop) [DecidablePred p] (x:ℝ) :
      (∑ z:I,if p z then x else 0)=x*((univ.filter p).card:ℝ):=by
    rw [←sum_filter];simp [mul_comm]
  have cost : (∑ z:I,slack r (f z)) = (∑ z:I,(f z:ℝ)^2)-(2*r+3)*(∑ z:I,(f z:ℝ))+
      (r:ℝ)*(r+3)*(Fintype.card I)+4*((univ.filter (fun z=>f z%3≠r)).card:ℝ):=by
    simp only [slack]
    have expand (x:ℝ):(x-r)*(x-r-3)=x^2-(2*r+3)*x+(r:ℝ)*(r+3):=by ring
    simp only [expand,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,atom']
    ring
  rw [←cost]
  constructor
  · simpa only [atom] using (sum_le_sum (s:=univ) (fun z _=>(point_slack r (f z) low).1))
  have identity:(∑ z:I,((f z:ℝ)-r-(if f z=r+3 then 3 else 0)))=(∑ z:I,(f z:ℝ))-
      r*(Fintype.card I)-3*((univ.filter (fun z=>f z=r+3)).card:ℝ):=by
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,atom'];ring
  constructor
  · rw [←identity]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun z _=>(point_slack r (f z) low).2))
  constructor
  · intro z big
    have pos (i:I):0≤slack r (f i):=(abs_nonneg _).trans (point_slack r (f i) low).2
    have real:(r:ℝ)+3≤f z:=by exact_mod_cast big
    apply le_trans _ (single_le_sum (fun i _=>pos i) (mem_univ z))
    dsimp only [slack]
    split_ifs <;> nlinarith only [real]
  rw [mul_sum]
  exact sum_le_sum (fun z _=>square_slack r (f z) low)

#print axioms histogram_certificate
end Green33DilatedProfile
