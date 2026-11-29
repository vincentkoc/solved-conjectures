import Green33AsymmetricFibers

/-! Subtract the complete difference moment, keeping only off-center sum excess. -/
namespace Green33AsymmetricGap
open Finset Green33Multiplicity Green33ReflectionRigidity Green33BipartiteEnergy
open Green33TailEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def moment (r : ℝ) := (r-1)*(r-2)

private theorem positive_moment (n : ℕ) : 0≤moment n := by
  by_cases b : 2≤n
  · have h : (2:ℝ)≤n := by exact_mod_cast b
    exact mul_nonneg (by linarith) (by linarith)
  · interval_cases n <;> norm_num [moment]

/-- Keeping the square of the actual signed discrepancy improves the coefficient
when the number of unpaired labels is comparable to the largest difference fiber. -/
theorem sharpened_point (r d u D : ℕ) (pos : 0<r) (shift : r≤d+u) (cap : d≤D) :
    ((u:ℝ)+D)*(moment r-moment d) ≤
      (u:ℝ)*(u+2*D+1)*((r-2:ℕ):ℝ) := by
  let b := (u:ℝ)+D
  have bn : 0≤b := by dsimp [b];positivity
  have mult : 0≤(u:ℝ)*(u+2*D+1) := by positivity
  by_cases lo : r≤2
  · have hd := positive_moment d
    have hr : moment r=0 := by interval_cases r <;> norm_num [moment] at *
    rw [hr,zero_sub,show r-2=0 by omega,Nat.cast_zero,mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos bn (neg_nonpos.mpr hd)
  have rr : 2≤r := by omega
  rw [Nat.cast_sub rr,Nat.cast_ofNat]
  let x := (r:ℝ)-2
  have xn : 0≤x := by dsimp only [x];exact sub_nonneg.mpr (by exact_mod_cast rr)
  have xb : x≤b := by dsimp only [x,b];exact_mod_cast (show (r:ℤ)-2≤(u:ℤ)+D by omega)
  by_cases rd : r≤d
  · have le : (r:ℝ)≤d := by exact_mod_cast rd
    have hr : (2:ℝ)≤r := by exact_mod_cast rr
    have z := mul_nonneg (sub_nonneg.mpr le) (show 0≤(d:ℝ)+r-3 by linarith)
    have neg : moment r-moment d≤0 := by dsimp [moment];nlinarith only [z]
    exact (mul_nonpos_of_nonneg_of_nonpos bn neg).trans (mul_nonneg mult xn)
  let w := (r:ℝ)-d
  have wp : 1≤w := by dsimp only [w];exact_mod_cast (show (1:ℤ)≤(r:ℤ)-d by omega)
  have wu : w≤u := by dsimp only [w];exact_mod_cast (show (r:ℤ)-d≤u by omega)
  have ub : (u:ℝ)≤b := by dsimp [b];linarith [Nat.cast_nonneg (α:=ℝ) D]
  have exactDiff : moment r-moment d=2*w*x-w*(w-1) := by dsimp only [moment,w,x];ring
  have pay := mul_le_mul_of_nonneg_left xb (mul_nonneg (by linarith : 0≤w) (by linarith : 0≤w-1))
  have monotone := mul_nonneg (sub_nonneg.mpr wu) (show 0≤2*b-u-w+1 by linarith)
  have mono := mul_nonneg monotone xn
  change b*(moment r-moment d)≤(u:ℝ)*(u+2*D+1)*x
  rw [exactDiff]
  dsimp only [b] at pay mono ⊢
  nlinarith only [pay,mono]

theorem missing_balance (A : Finset G) (c : G) : unpaired A c+reps A c=A.card := by
  rw [←card_reflectedPart]
  exact card_sdiff_add_card_eq_card (filter_subset ..)

theorem off_moment (A : Finset G) (c : G) :
    (∑ t∈univ.erase (0:G), (moment (reps A (c+t))-moment (diffReps A t))) =
      moment A.card-moment (reps A c) := by
  have shift := Equiv.sum_comp (Equiv.addLeft c) (fun s => moment (reps A s))
  have eqp (x:ℝ) : moment x=(x-3/2)^2-1/4 := by dsimp [moment];ring
  have eq : (∑ s,moment (reps A s))=∑ s,moment (diffReps A s) := by
    simp only [eqp,sum_sub_distrib,centered_energy_eq]
  have zero : diffReps A 0=A.card := by simp only [diffReps,sub_eq_zero,←diag_eq_filter,diag_card]
  have b := sum_erase_add univ (fun t=>moment (reps A (c+t))-moment (diffReps A t)) (mem_univ (0:G))
  change (∑ t,moment (reps A (c+t)))=_ at shift
  have allZero : (∑ x:G,(moment (reps A (c+x))-moment (diffReps A x)))=0 := by
    rw [sum_sub_distrib,shift,eq,sub_self]
  rw [allZero,add_zero,zero] at b
  linarith

theorem off_tail (A : Finset G) (c : G) :
    (∑ t∈univ.erase (0:G),(reps A (c+t)-2))+(reps A c-2)=tail A := by
  have shift := Equiv.sum_comp (Equiv.addLeft c) (fun t=>reps A t-2)
  have b := sum_erase_add univ (fun t=>reps A (c+t)-2) (mem_univ (0:G))
  simpa only [add_zero,tail] using b.trans shift

/-- Full-cover moment bound with an arbitrary center and a cap on all off-zero differences. -/
theorem centered_cost (A : Finset G) (full : A+A=univ) (c : G) (D : ℕ)
    (cap : ∀ t≠0,diffReps A t≤D) :
    let u := (unpaired A c:ℝ)
    let m := (reps A c:ℝ)
    let k := (A.card:ℝ)
    (u+D)*(moment k-moment m)≤u*(u+2*D+1)*(tail A-(reps A c-2:ℕ):ℝ) := by
  let u := unpaired A c
  have le (t : G) (ht : t∈univ.erase (0:G)) := sharpened_point (reps A (c+t)) (diffReps A t) u D
    (cover_counts_le A full (c+t)).1 (fiber_le A c t) (cap t (mem_erase.mp ht).1)
  have b := sum_le_sum le
  simp only [←mul_sum,off_moment,←Nat.cast_sum] at b
  have z : ((∑ t∈univ.erase (0:G),(reps A (c+t)-2:ℕ)):ℕ)+((reps A c-2:ℕ))=tail A := off_tail A c
  have z' : (((∑ t∈univ.erase (0:G),(reps A (c+t)-2:ℕ)):ℕ):ℝ)+((reps A c-2:ℕ):ℝ)=tail A := by
    exact_mod_cast z
  rw [show (((∑ t∈univ.erase (0:G),(reps A (c+t)-2:ℕ)):ℕ):ℝ)=(tail A:ℝ)-(reps A c-2:ℕ) by linarith only [z']] at b
  exact b

#print axioms sharpened_point
#print axioms missing_balance
#print axioms off_moment
#print axioms off_tail
#print axioms centered_cost
end Green33AsymmetricGap
