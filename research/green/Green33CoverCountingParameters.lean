import Green33CoverCountingFinite
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Sqrt

/-! Uniform parameter bounds at the critical size for counting all near-covers. -/
open Filter
open scoped Topology
namespace Green33CoverCounting
variable {ι : Type*} {l : Filter ι}

private theorem half_pairs (k : ℕ) : k^2 ≤ 8*(k/2+1).choose 2 + 1 := by
  let s := k/2
  have bd : k ≤ 2*s+1 := by dsimp [s]; omega
  have cast : (k:ℝ) ≤ 2*(s:ℝ)+1 := by exact_mod_cast bd
  have sq := mul_self_le_mul_self (Nat.cast_nonneg k (α:=ℝ)) cast
  have fin : (k:ℝ)^2 ≤ 8*((s+1).choose 2:ℕ)+1 := by
    rw [Nat.cast_choose_two,Nat.cast_add_one]
    nlinarith
  exact_mod_cast fin

/-- Normalize the integer truncation in the pair surplus before selecting
the prefix. The estimate is uniform over all seeds at these parameters. -/
theorem counting_parameters (n : ι→ℕ+) (k h : ι→ℕ)
    (grow : Tendsto (fun i => (n i).val) l atTop)
    (critical : Tendsto (fun i => (k i:ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2)))
    (allowance : Tendsto (fun i => (h i:ℝ)/(n i:ℝ)) l (𝓝 0)) :
    Tendsto k l atTop ∧ (∀ᶠ i in l, 2*k i≤(n i).val ∧ (n i).val ≤ (k i)^2 ∧
      (n i).val ≤ 8*((k i/2+1).choose 2-surplus (n i).val (k i) (h i))) ∧
    ∀ t : ℕ, Tendsto (fun i => costBound (n i).val (k i) (h i) t) l (𝓝 ((15/16:ℝ)^t)) := by
  have np (i : ι) : (0:ℝ)<n i := by exact_mod_cast (n i).pos
  have nt : Tendsto (fun i => (n i:ℝ)) l atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow
  have st := Real.tendsto_sqrt_atTop.comp nt
  have sp (i : ι) := Real.sqrt_pos.mpr (np i)
  have kg : Tendsto k l atTop := by
    apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
    simpa only [Function.comp_apply,div_mul_cancel₀ _ (sp _).ne'] using critical.pos_mul_atTop (by positivity) st
  have sq : Tendsto (fun i => (k i:ℝ)^2/(n i:ℝ)) l (𝓝 2) := by
    simpa only [div_pow,Real.sq_sqrt (np _).le,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] using critical.pow 2
  have lin : Tendsto (fun i => (k i:ℝ)/(n i:ℝ)) l (𝓝 0) := by
    simpa only [Function.comp_apply,div_div,Real.mul_self_sqrt (np _).le] using critical.div_atTop st
  have inv : Tendsto (fun i => 1/(n i:ℝ)) l (𝓝 0) := tendsto_const_nhds.div_atTop nt
  have pairs : Tendsto (fun i => (((k i+1).choose 2:ℕ):ℝ)/(n i:ℝ)) l (𝓝 1) := by
    have lim := (sq.add lin).div_const 2
    norm_num at lim
    apply lim.congr
    intro i
    rw [Nat.cast_choose_two,Nat.cast_add_one]
    ring
  have delta := ((pairs.add allowance).sub_const 1).abs
  norm_num at delta
  have tail : Tendsto (fun i => (surplus (n i).val (k i) (h i):ℝ)/(n i:ℝ)) l (𝓝 0) := by
    apply squeeze_zero (fun i => by positivity) _ delta
    intro i
    by_cases pos : (n i).val ≤ (k i+1).choose 2+h i
    · rw [surplus,Nat.cast_sub pos,Nat.cast_add]
      change _ ≤ |_/(_ : ℝ)+_/_-1|
      apply le_trans _ (le_abs_self _)
      rw [sub_div,add_div,div_self (np i).ne']
    · rw [surplus,Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,zero_div]
      exact abs_nonneg _
  have constraints : ∀ᶠ i in l, 2*k i≤(n i).val ∧ (n i).val≤(k i)^2 ∧
      (n i).val ≤ 8*((k i/2+1).choose 2-surplus (n i).val (k i) (h i)) := by
    have gap := inv.add (tail.const_mul 8)
    norm_num at gap
    filter_upwards [lin.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
      sq.eventually_const_lt (by norm_num : (7/4:ℝ)<2),gap.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with i a b c
    have ax := (div_lt_iff₀ (np i)).mp a
    have bx := (lt_div_iff₀ (np i)).mp b
    simp only [←one_div] at c
    change 1/(n i:ℝ)+8*((surplus (n i).val (k i) (h i):ℝ)/(n i:ℝ))<1/2 at c
    have cx : 1+8*(surplus (n i).val (k i) (h i):ℝ) < (1/2:ℝ)*(n i:ℝ) := by
      apply (div_lt_iff₀ (np i)).mp
      simpa only [add_div,mul_div_assoc] using c
    have enough : (n i).val+1+8*surplus (n i).val (k i) (h i) ≤ (k i)^2 := by
      exact_mod_cast (show (n i:ℝ)+1+8*surplus (n i).val (k i) (h i) ≤ (k i:ℝ)^2 by linarith)
    have hp := half_pairs (k i)
    refine ⟨?_,?_,by omega⟩
    · exact_mod_cast (show 2*(k i:ℝ) ≤ (n i:ℝ) by linarith)
    · omega
  refine ⟨kg,constraints,fun t => ?_⟩
  have high := (((sq.add (lin.const_mul 2)).sub_const 2).add (allowance.const_mul 4)).div sq (by norm_num)
  have low := (tail.div sq (by norm_num)).const_mul (2*(t:ℝ))
  have lim := (((high.const_mul 256).add_const ((15/16:ℝ)^t)).add low)
  norm_num at lim
  apply lim.congr
  intro i
  by_cases kz : k i=0
  · simp [costBound,kz]
  · have kn : (k i:ℝ)≠0 := by exact_mod_cast kz
    have nn := (np i).ne'
    change 256*((((k i:ℝ)^2/n i+2*((k i:ℝ)/n i)-2)+4*((h i:ℝ)/n i))/((k i:ℝ)^2/n i))+
      (15/16:ℝ)^t+2*t*((surplus (n i).val (k i) (h i):ℝ)/n i/((k i:ℝ)^2/n i))=_
    unfold costBound
    field_simp

#print axioms counting_parameters
end Green33CoverCounting
