import Green35PolynomialRatio

/-! A quantitative lower approximation at every polynomial degree budget. -/
namespace Green35Polynomial
open Finset Polynomial Green35Window Filter
open scoped Topology

private theorem nonempty_ratios {n : ℕ} (hn : 0 < n) :
    (1:ℝ)/((n:ℝ)*height ((1:ℝ[X])^2)) ∈ ratios n := by
  refine ⟨1,one_ne_zero,by simpa using hn,?_,by simp⟩
  intro i
  rw [coeff_one];split <;> norm_num

theorem A_pos {n : ℕ} (hn : 0 < n) : 0 < A n := by
  have pos : 0 < (1:ℝ)/((n:ℝ)*height ((1:ℝ[X])^2)) := by
    exact div_pos zero_lt_one (mul_pos (by exact_mod_cast hn) (height_pos (pow_ne_zero _ one_ne_zero)))
  exact pos.trans_le (le_csSup (show BddAbove (ratios n) from ⟨B, fun _ => ratio_le_B hn⟩) (nonempty_ratios hn))

theorem A_le_B {n : ℕ} (hn : 0 < n) : A n ≤ B :=
  csSup_le ⟨_,nonempty_ratios hn⟩ (fun _ => ratio_le_B hn)

/-- A window-feasible `n`-vector smoothed across `h` integer sites gives a
degree budget `m=n+h-1` with relative lower factor `nh/(m(h+1))`. -/
theorem finite_rate {n h m : ℕ} (hn : 0 < n) (hh : 0 < h) (hm : m=n+h-1) :
    ((n:ℝ)*h/(m*(h+1))) * B ≤ A m := by
  have mp : 0 < m := by omega
  have mr : (0:ℝ) < m := by exact_mod_cast mp
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  have hr : (0:ℝ) < h := by exact_mod_cast hh
  let s := (n:ℝ)*h/(m*(h+1))
  have sp : 0 < s := by dsimp [s];positivity
  have ap := A_pos mp
  have w : s/A m ≤ value n := by
    apply le_csInf (feasible_nonempty hn)
    rintro M ⟨hM,p,hp,cap⟩
    let Q := smooth p h
    have QE : Q.eval 1=1 := eval_smooth hp hh
    have qn : Q≠0 := by intro z;rw [z] at QE;norm_num at QE
    have mem : 1/((m:ℝ)*height (Q^2)) ∈ ratios m := by
      refine ⟨Q,qn,hm ▸ smooth_degree p hn hh, smooth_nonneg hp,?_⟩
      rw [QE,one_pow]
    have score := le_csSup (show BddAbove (ratios m) from ⟨B,fun _ => ratio_le_B mp⟩) mem
    change 1/((m:ℝ)*height (Q^2)) ≤ A m at score
    have one := (div_le_iff₀ (mul_pos mr (height_pos (pow_ne_zero _ qn)))).mp score
    let K := ((h:ℝ)+1)*M/(n*h)
    have HK : height (Q^2) ≤ K := by
      apply sup'_le
      intro k _
      have nonneg : 0 ≤ (Q^2).coeff k := by
        rw [pow_two,coeff_mul]
        exact sum_nonneg fun ij _ => mul_nonneg (smooth_nonneg hp _) (smooth_nonneg hp _)
      rw [abs_of_nonneg nonneg]
      exact smooth_square_coeff hn hh hM cap k
    have large : 1 ≤ A m*(m*K) := one.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left HK mr.le) ap.le)
    have cancel : s*((m:ℝ)*K) = M := by dsimp [s,K];field_simp
    apply (div_le_iff₀ ap).mpr
    calc
      s = s*1 := (mul_one s).symm
      _ ≤ s*(A m*(m*K)) := mul_le_mul_of_nonneg_left large sp.le
      _ = M*A m := by rw [mul_left_comm s (A m),cancel,mul_comm]
  have c := (div_le_iff₀ ap).mp (w.trans (bracket hn).1.1)
  change s*(Green35.c ⊤).toReal⁻¹ ≤ A m
  rw [← div_eq_mul_inv,div_le_iff₀ green_positive,mul_comm (A m)]
  exact c

/-- Schinzel–Schmidt's coefficient ratio at *every* positive size, with
an explicit square-root error. -/
theorem all_degrees {m : ℕ} (hm : 0 < m) :
    ((Real.sqrt m-1)/(Real.sqrt m+1))*B ≤ A m ∧ A m ≤ B := by
  let s := Real.sqrt m
  let h := ⌈s⌉₊
  let n := m-h+1
  have mpos : (0:ℝ) < m := by exact_mod_cast hm
  have mone : (1:ℝ) ≤ m := by exact_mod_cast hm
  have sone : 1 ≤ s := Real.one_le_sqrt.mpr mone
  have sp : 0 < s := by linarith
  have lo : s ≤ (h:ℝ) := Nat.le_ceil _
  have hi : (h:ℝ) < s+1 := Nat.ceil_lt_add_one sp.le
  have hm' : h ≤ m := Nat.ceil_le.mpr (Real.sqrt_le_self_iff.mpr (Or.inr mone))
  have hp : 0 < h := by exact_mod_cast (sp.trans_le lo)
  have np : 0 < n := by dsimp [n];omega
  have sizes : m=n+h-1 := by dsimp [n];omega
  have ncast : (n:ℝ) = (m:ℝ)-h+1 := by dsimp [n];push_cast [Nat.cast_sub hm'];ring
  have ssq : s^2=(m:ℝ) := Real.sq_sqrt mpos.le
  have part₁ : (s-1)/s ≤ (n:ℝ)/m := by
    rw [div_le_div_iff₀ sp mpos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hi.le) sp.le]
  have part₂ : s/(s+1) ≤ (h:ℝ)/(h+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have estimate : (s-1)/(s+1) ≤ (n:ℝ)*h/(m*(h+1)) := by
    calc
      _ = ((s-1)/s)*(s/(s+1)) := by field_simp
      _ ≤ ((n:ℝ)/m)*(h/(h+1)) := mul_le_mul part₁ part₂ (by positivity) (by positivity)
      _ = _ := by rw [div_mul_div_comm]
  refine ⟨(mul_le_mul_of_nonneg_right estimate (inv_nonneg.mpr green_positive.le)).trans
    (finite_rate np hp sizes), A_le_B hm⟩

/-- The absolute error is at most `2B/(sqrt m + 1)`. -/
theorem error_bound {m : ℕ} (hm : 0 < m) :
    0 ≤ B-A m ∧ B-A m ≤ 2*B/(Real.sqrt m+1) := by
  obtain ⟨lower,upper⟩ := all_degrees hm
  refine ⟨sub_nonneg.mpr upper,?_⟩
  calc
    _ ≤ B-((Real.sqrt m-1)/(Real.sqrt m+1))*B := sub_le_sub_left lower _
    _ = _ := by field_simp;ring

/-- The source ratios converge to the continuous norm-ratio supremum along all degree budgets. -/
theorem tendsto_A : Tendsto A atTop (𝓝 B) := by
  have sqtop : Tendsto (fun m : ℕ => Real.sqrt (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun m : ℕ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have small : Tendsto (fun m : ℕ => 2*B/(Real.sqrt m + 1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp sqtop).const_mul (2*B)
  have low : Tendsto (fun m : ℕ => B-2*B/(Real.sqrt m+1)) atTop (𝓝 B) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=B)).sub small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    linarith [(error_bound hm).2]
  · filter_upwards [eventually_gt_atTop 0] with m hm
    exact A_le_B hm

#print axioms tendsto_A

#print axioms A_pos
#print axioms A_le_B
#print axioms finite_rate
#print axioms all_degrees
#print axioms error_bound
end Green35Polynomial
