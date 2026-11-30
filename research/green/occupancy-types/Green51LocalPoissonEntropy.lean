import Green51BinomialTypeLikelihood
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # The limiting Poisson relative entropy on a finite support -/

open scoped Pointwise

open Finset Real Filter Topology Asymptotics
namespace Green51OccupancyTypes
open scoped Classical

noncomputable def poisson_atom (j : ℕ) : ℝ := exp (-1)/(j.factorial:ℝ)
noncomputable def poisson_cost (S : Finset ℕ) (μ : ℕ → ℝ) := ∑ j∈S,μ j*log (μ j/poisson_atom j)

theorem choose_rate (j : ℕ) : Tendsto (fun a : ℕ => (a.choose j:ℝ)/(a:ℝ)^j) atTop (𝓝 (1/(j.factorial:ℝ))) := by
  have fac : (0:ℝ)<j.factorial := by exact_mod_cast Nat.factorial_pos j
  have nz : ∀ᶠ n : ℕ in atTop,(n:ℝ)^j/j.factorial≠0 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    positivity
  have h := ((isEquivalent_iff_tendsto_one nz).mp (isEquivalent_choose j)).div_const (j.factorial:ℝ)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  dsimp
  field_simp

theorem binomial_limit (j : ℕ) :
    Tendsto (fun a : ℕ => binomial_atom a j (1/(a:ℝ)) (1-1/(a:ℝ))) atTop (𝓝 (poisson_atom j)) := by
  have head : Tendsto (fun a : ℕ => (1-1/(a:ℝ))^a) atTop (𝓝 (exp (-1))) := by
    simpa only [neg_div,sub_eq_add_neg] using tendsto_one_add_div_pow_exp (-1)
  have one := ((tendsto_const_nhds (x:=(1:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat).pow j
  rw [sub_zero,one_pow] at one
  have both := (choose_rate j).mul (head.div one (by norm_num))
  simp only [div_one] at both
  rw [poisson_atom,div_eq_mul_one_div, mul_comm (exp (-1))]
  apply both.congr'
  filter_upwards [eventually_ge_atTop j,eventually_gt_atTop (1:ℕ)] with a aj big
  have ac : (1:ℝ)<a := by exact_mod_cast big
  have ne : 1-1/(a:ℝ)≠0 := (sub_pos.mpr ((div_lt_one (by linarith)).mpr ac)).ne'
  have split : (1-1/(a:ℝ))^a/(1-1/(a:ℝ))^j=(1-1/(a:ℝ))^(a-j) := by
    apply (div_eq_iff (pow_ne_zero _ ne)).mpr
    rw [←pow_add,Nat.sub_add_cancel aj]
  change (a.choose j:ℝ)/(a:ℝ)^j*((1-1/(a:ℝ))^a/(1-1/(a:ℝ))^j)=_
  rw [split,binomial_atom,div_pow,one_pow]
  ring

theorem finite_entropy_limit (S : Finset ℕ) (μ : ℕ → ℝ) (off : ∀ j∉S,μ j=0) :
    Tendsto (fun a : ℕ => divergence a (1/(a:ℝ)) (1-1/(a:ℝ)) μ) atTop (𝓝 (poisson_cost S μ)) := by
  have atom (j : ℕ) : Tendsto (fun a : ℕ => μ j*log (likelihood a (1/(a:ℝ)) (1-1/(a:ℝ)) μ j))
      atTop (𝓝 (μ j*log (μ j/poisson_atom j))) := by
    by_cases zero : μ j=0
    · simp [zero]
    · have pos : 0<poisson_atom j := by unfold poisson_atom;positivity
      exact ((tendsto_const_nhds (x:=μ j)).div (binomial_limit j) pos.ne').log (div_ne_zero zero pos.ne') |>.const_mul _
  have lim := tendsto_finsetSum S (fun j _ => atom j)
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (S.sup id)] with a ha
  apply sum_subset (fun j hj => mem_range.mpr (Nat.lt_succ_of_le ((le_sup (f:=id) hj).trans ha)))
  intro j _ miss
  rw [off j miss,zero_mul]

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.poisson_atom
#print axioms Green51OccupancyTypes.poisson_cost
#print axioms Green51OccupancyTypes.choose_rate
#print axioms Green51OccupancyTypes.binomial_limit
#print axioms Green51OccupancyTypes.finite_entropy_limit
