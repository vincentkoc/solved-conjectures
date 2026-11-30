import Mathlib
import FormalConjectures.Arxiv.«2607.05739».TanArctanSum

/-! A fourth-order centered potential for the complementary arctangent sum. -/
noncomputable section
open Real Set
namespace Arxiv.«2607.05739».PhaseDeterminant

def potential (v : ℝ) := Real.log v + (5/24:ℝ)/v^2 - (19/192:ℝ)/v^4

def defect (x : ℝ) := Real.log (2+x)-Real.log (2-x)-Real.arctan x +
  (5/24:ℝ)*((2*x/(2+x))^2-(2*x/(2-x))^2) -
  (19/192:ℝ)*((2*x/(2+x))^4-(2*x/(2-x))^4)

def slope (x : ℝ) := x^6*(12080+2776*x^2+71*x^4)/(3*(4-x^2)^5*(1+x^2))

theorem defect_derivative {x : ℝ} (hx : x∈Icc 0 1) : HasDerivAt defect (slope x) x := by
  obtain ⟨lo,hi⟩ := hx
  have hp : 2+x≠0 := by linarith
  have hm : 2-x≠0 := by linarith
  have hd : 4-x^2≠0 := by nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]
  have de : 1+x^2≠0 := by positivity
  have plus : HasDerivAt (fun y : ℝ => 2+y) 1 x := (hasDerivAt_id x).const_add 2
  have minus : HasDerivAt (fun y : ℝ => 2-y) (-1) x := (hasDerivAt_id x).const_sub 2
  have num : HasDerivAt (fun y : ℝ => 2*y) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  have p := num.div plus hp
  have m := num.div minus hm
  have base := ((plus.log hp).sub (minus.log hm)).sub (Real.hasDerivAt_arctan x)
  have quadratic := ((p.pow 2).sub (m.pow 2)).const_mul (5/24:ℝ)
  have quartic := ((p.pow 4).sub (m.pow 4)).const_mul (19/192:ℝ)
  apply ((base.add quadratic).sub quartic).congr_deriv
  unfold slope
  simp only [Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem slope_bounds {x : ℝ} (hx : x∈Icc 0 1) : 0≤ slope x ∧ slope x≤21000*x^6 := by
  obtain ⟨lo,hi⟩ := hx
  have h2 : x^2≤1 := by nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]
  have h4 : x^4≤1 := calc
    x^4 = (x^2)^2 := by ring
    _ ≤ 1^2 := pow_le_pow_left₀ (sq_nonneg _) h2 _
    _ = 1 := by norm_num
  have hd : 1≤(4-x^2)^5 := one_le_pow₀ (by linarith : 1≤4-x^2)
  have hn : 1≤1+x^2 := by linarith [sq_nonneg x]
  have den : 1≤3*(4-x^2)^5*(1+x^2) := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hd) hn
  unfold slope
  constructor
  · exact div_nonneg (by positivity) (by linarith)
  · calc
      _ ≤ x^6*(12080+2776*x^2+71*x^4) := div_le_self (by positivity) den
      _ ≤ x^6*21000 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := mul_comm _ _

theorem defect_bounds {x : ℝ} (hx : x∈Icc 0 1) : 0≤defect x ∧ defect x≤3000*x^7 := by
  have nonneg (f g : ℝ → ℝ) (hd : ∀ t∈Icc 0 1,HasDerivAt f (g t) t)
      (pos : ∀ t∈Icc 0 1,0≤g t) (atZero : f 0=0) : 0≤f x := by
    have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) (fun t ht => pos t (interior_subset ht))
    simpa only [atZero] using mono (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩) hx hx.1
  refine ⟨nonneg _ _ (fun _ => defect_derivative) (fun _ h => (slope_bounds h).1) (by norm_num [defect]),?_⟩
  apply sub_nonneg.mp
  refine nonneg (fun t => 3000*t^7-defect t) (fun t => 21000*t^6-slope t) ?_ ?_ ?_
  · intro t ht
    have h : HasDerivAt (fun y : ℝ => 3000*y^7) (21000*t^6) t := by
      convert (hasDerivAt_pow 7 t).const_mul (3000:ℝ) using 1 <;> first | rfl | ring
    exact h.sub (defect_derivative ht)
  · exact fun _ ht => sub_nonneg.mpr (slope_bounds ht).2
  · norm_num [defect]

end Arxiv.«2607.05739».PhaseDeterminant
end

/- The explicit centered logarithm constant, obtained by a summable telescoping defect. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace Arxiv.«2607.05739».PhaseDeterminant

def logDefect (x : ℝ) := Real.log (1+x/2)-Real.log (1-x/2)-Real.arctan x
def increments (k : ℕ) := logDefect (1/((k:ℝ)+1))
def phaseConstant : ℝ := -Real.log (1/2) - ∑' k : ℕ, increments k

theorem logDefect_bounds {x : ℝ} (h : x∈Set.Icc 0 1) : 0≤logDefect x ∧ logDefect x≤x^3 := by
  let g := fun t : ℝ => 5*t^2/((4-t^2)*(1+t^2))
  have deriv (t : ℝ) (ht : t∈Set.Icc 0 1) : HasDerivAt logDefect (g t) t := by
    obtain ⟨lo,hi⟩ := ht
    have a : HasDerivAt (fun y : ℝ => 1+y/2) (1/2) t := ((hasDerivAt_id t).div_const 2).const_add 1
    have b : HasDerivAt (fun y : ℝ => 1-y/2) (-(1/2)) t := ((hasDerivAt_id t).div_const 2).const_sub 1
    have tm : 1-t/2≠0 := by linarith
    have d : 4-t^2≠0 := by nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]
    apply (((a.log (by linarith)).sub (b.log tm)).sub (Real.hasDerivAt_arctan t)).congr_deriv
    dsimp only [g]
    have a0 : 2-t≠0 := by linarith
    field_simp
    ring
  have gb (t : ℝ) (ht : t∈Set.Icc 0 1) : 0≤g t ∧ g t≤3*t^2 := by
    obtain ⟨lo,hi⟩ := ht
    have sq : t^2≤1 := by nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]
    have den : 3≤(4-t^2)*(1+t^2) := by
      nlinarith [mul_nonneg (by linarith : 0≤4-t^2) (sq_nonneg t)]
    constructor
    · exact div_nonneg (by positivity) (by linarith)
    · apply (div_le_iff₀ (by linarith : 0<(4-t^2)*(1+t^2))).mpr
      nlinarith [mul_le_mul_of_nonneg_left den (show 0≤3*t^2 by positivity)]
  have nonneg (f g : ℝ → ℝ) (hd : ∀ t∈Set.Icc 0 1,HasDerivAt f (g t) t)
      (hg : ∀ t∈Set.Icc 0 1,0≤g t) (h0 : f 0=0) : 0≤f x := by
    have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) (fun t ht => hg t (interior_subset ht))
    simpa only [h0] using mono (show (0:ℝ)∈Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩) h h.1
  refine ⟨nonneg _ _ deriv (fun t ht => (gb t ht).1) (by simp [logDefect]),?_⟩
  apply sub_nonneg.mp
  exact nonneg (fun t => t^3-logDefect t) (fun t => 3*t^2-g t)
    (fun t ht => (by simpa using hasDerivAt_pow 3 t : HasDerivAt (fun y : ℝ => y^3) (3*t^2) t).sub (deriv t ht))
    (fun t ht => sub_nonneg.mpr (gb t ht).2) (by simp [logDefect])

theorem increment_sum : Summable increments := by
  have bound (k : ℕ) := logDefect_bounds (x:=1/((k:ℝ)+1))
    (show _∈Set.Icc (0:ℝ) 1 from ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k])⟩)
  apply Summable.of_nonneg_of_le (fun k => (bound k).1) (fun k => (bound k).2)
  have h := (summable_nat_add_iff (f:=fun k : ℕ => 1/(k:ℝ)^3) 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<3))
  simpa [one_div_pow] using h

theorem finite_angle (n : ℕ) :
    angleSum n-Real.log ((n:ℝ)+1/2) = -Real.log (1/2)-∑ k∈range n,increments k := by
  induction n with
  | zero => simp [angleSum]
  | succ n ih =>
    let v := (n:ℝ)+1
    have vp : 0<v := by dsimp [v];positivity
    have vm : 0<v-1/2 := by dsimp [v];linarith [Nat.cast_nonneg (α:=ℝ) n]
    have p : 1+1/v/2=(v+1/2)/v := by field_simp
    have m : 1-1/v/2=(v-1/2)/v := by field_simp
    have d : increments n=Real.log (v+1/2)-Real.log (v-1/2)-Real.arctan (1/v) := by
      change logDefect (1/v)=_
      simp only [logDefect,p,m,Real.log_div (by positivity : v+1/2≠0) vp.ne',Real.log_div vm.ne' vp.ne']
      ring
    have angle : angleSum (n+1)=angleSum n+Real.arctan (1/v) := by
      unfold angleSum
      rw [Finset.sum_Icc_succ_top (by omega : 1≤n+1)]
      simp [v]
    rw [angle,Nat.cast_succ,Finset.sum_range_succ,d,show v-1/2=(n:ℝ)+1/2 by dsimp [v];ring]
    dsimp only [v]
    linarith only [ih]

theorem centered_angle_constant : Tendsto (fun n : ℕ => angleSum n-Real.log ((n:ℝ)+1/2)) atTop (𝓝 phaseConstant) := by
  simp_rw [finite_angle]
  exact tendsto_const_nhds.sub increment_sum.hasSum.tendsto_sum_nat

end Arxiv.«2607.05739».PhaseDeterminant
end

/- A sixth-order remainder for the original angle sum at the original phase constant. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace Arxiv.«2607.05739».PhaseDeterminant

def centeredError (n : ℕ) : ℝ := angleSum n-potential ((n:ℝ)+1/2)-phaseConstant

theorem centered_limit : Tendsto centeredError atTop (𝓝 0) := by
  let r := fun n : ℕ => angleSum n-Real.log ((n:ℝ)+1/2)-phaseConstant
  have negPow (a : ℝ) (k : ℕ) (hk : k≠0) (b : ℝ) :
      Tendsto (fun n : ℕ => a/((n:ℝ)+b)^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (α:=ℝ) hk).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [sub_self] using centered_angle_constant.sub_const phaseConstant
  have lim := (hr.sub (negPow (5/24) 2 (by decide) (1/2))).add (negPow (19/192) 4 (by decide) (1/2))
  simp only [sub_zero,add_zero] at lim
  apply lim.congr
  intro n
  dsimp [centeredError,r,potential]
  ring

theorem defect_step {v : ℝ} (hv : 1≤v) :
    defect (1/v)=potential (v+1/2)-potential (v-1/2)-Real.arctan (1/v) := by
  have vp : v≠0 := by linarith
  have hp : v+1/2≠0 := by linarith
  have hm : v-1/2≠0 := by linarith
  have pp : 2+1/v≠0 := by positivity
  have mm : 2-1/v≠0 := by have ub : 1/v≤1 := (div_le_iff₀ (by linarith : 0<v)).mpr (by linarith);linarith
  have plus : 2+1/v = 2*(v+1/2)/v := by field_simp
  have minus : 2-1/v = 2*(v-1/2)/v := by field_simp
  have logeq : Real.log (2+1/v)-Real.log (2-1/v)=Real.log (v+1/2)-Real.log (v-1/2) := by
    rw [plus,minus,Real.log_div (mul_ne_zero (by norm_num) hp) vp,Real.log_div (mul_ne_zero (by norm_num) hm) vp,
      Real.log_mul (by norm_num) hp,Real.log_mul (by norm_num) hm]
    ring
  unfold defect potential
  rw [logeq]
  field_simp
  ring

theorem error_step (n : ℕ) : centeredError n-centeredError (n+1)=defect (1/((n:ℝ)+1)) := by
  have h : angleSum (n+1)=angleSum n+Real.arctan (1/((n:ℝ)+1)) := by
    unfold angleSum
    rw [Finset.sum_Icc_succ_top (by omega : 1≤n+1)]
    simp
  rw [defect_step (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1≤(n:ℝ)+1)]
  simp only [centeredError,h,Nat.cast_succ,show ∀ z : ℝ,z+1-1/2=z+1/2 by intro z;ring]
  ring

theorem tail_budget {v : ℝ} (hv : 0<v) :
    (1/(v+1))^7≤1/v^6-1/(v+1)^6 := by
  have vs : 0<v+1 := by positivity
  rw [one_div_pow]
  field_simp
  ring_nf
  first | linarith | nlinarith [pow_pos hv 2,pow_pos hv 3,pow_pos hv 4,pow_pos hv 5,pow_pos hv 6]

theorem fourth_order (n : ℕ) (hn : 1≤n) : 0≤centeredError n ∧ centeredError n≤3000/(n:ℝ)^6 := by
  have h (k : ℕ) (hk : 1≤k) : 0≤centeredError k-centeredError (k+1) ∧
      centeredError k-centeredError (k+1)≤3000/(k:ℝ)^6-3000/((k:ℝ)+1)^6 := by
    rw [error_step]
    have kp : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
    have i : 1/((k:ℝ)+1)∈Set.Icc (0:ℝ) 1 :=
      ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
    have b := defect_bounds i
    refine ⟨b.1,b.2.trans ?_⟩
    convert mul_le_mul_of_nonneg_left (tail_budget kp) (by norm_num : (0:ℝ)≤3000) using 1 <;> ring
  -- Telescope the one-step bounds, then let the upper endpoint tend to infinity.
  have bounds (k : ℕ) (hk : n≤k) :
      centeredError k≤centeredError n ∧
      centeredError n-3000/(n:ℝ)^6≤centeredError k-3000/(k:ℝ)^6 := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ k hk ih =>
      obtain ⟨lo,hi⟩ := h k (hn.trans hk)
      rw [Nat.cast_succ]
      exact ⟨by linarith only [lo,ih.1],by linarith only [hi,ih.2]⟩
  have z : Tendsto (fun k : ℕ => 3000/(k:ℝ)^6) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (α:=ℝ) (by decide : 6≠0)).comp tendsto_natCast_atTop_atTop)
  have left := le_of_tendsto centered_limit ((eventually_ge_atTop n).mono (fun k hk => (bounds k hk).1))
  have right := ge_of_tendsto (centered_limit.sub z) ((eventually_ge_atTop n).mono (fun k hk => (bounds k hk).2))
  exact ⟨left,by linarith only [right]⟩

end Arxiv.«2607.05739».PhaseDeterminant
end

#print axioms Arxiv.«2607.05739».PhaseDeterminant.defect_derivative
#print axioms Arxiv.«2607.05739».PhaseDeterminant.slope_bounds
#print axioms Arxiv.«2607.05739».PhaseDeterminant.defect_bounds
#print axioms Arxiv.«2607.05739».PhaseDeterminant.logDefect_bounds
#print axioms Arxiv.«2607.05739».PhaseDeterminant.increment_sum
#print axioms Arxiv.«2607.05739».PhaseDeterminant.finite_angle
#print axioms Arxiv.«2607.05739».PhaseDeterminant.centered_angle_constant
#print axioms Arxiv.«2607.05739».PhaseDeterminant.centered_limit
#print axioms Arxiv.«2607.05739».PhaseDeterminant.defect_step
#print axioms Arxiv.«2607.05739».PhaseDeterminant.error_step
#print axioms Arxiv.«2607.05739».PhaseDeterminant.tail_budget
#print axioms Arxiv.«2607.05739».PhaseDeterminant.fourth_order
