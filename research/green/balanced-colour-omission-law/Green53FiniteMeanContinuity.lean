import Green53CoverageVariance

/-! # From vanishing mean-square error to mean absolute error and overlap -/

open scoped Pointwise

open Filter Finset Real
open scoped Topology Classical
namespace Green51BalancedOmissions

theorem mean_nonneg {X : Type*} [Fintype X] (f : X → ℝ) (h : ∀ x,0≤f x) : 0≤finite_mean f :=
  div_nonneg (sum_nonneg (fun x _ => h x)) (by positivity)

theorem mean_abs_of_square {X : ℕ → Type*} [∀ n,Fintype (X n)] [∀ n,Nonempty (X n)]
    (f : ∀ n,X n → ℝ) (h : Tendsto (fun n => finite_mean (fun x => (f n x)^2)) atTop (𝓝 0)) :
    Tendsto (fun n => finite_mean (fun x => |f n x|)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact .of_forall (fun n => ha.trans_le (mean_nonneg _ (fun _ => abs_nonneg _)))
  · intro b hb
    have lim := (h.const_mul (1/b)).const_add (b/2)
    rw [mul_zero,add_zero] at lim
    filter_upwards [lim.eventually_lt_const (by linarith : b/2<b)] with n hn
    apply lt_of_le_of_lt _ hn
    rw [←finite_mean_const (X:=X n) (b/2),←finite_mean_mul,←mean_add]
    apply finite_mean_mono
    intro x
    change |f n x| ≤ b/2+(1/b)*(f n x)^2
    field_simp
    nlinarith [sq_nonneg (|f n x|-b/2),sq_abs (f n x),sq_nonneg b]

theorem mean_min_limit {X : ℕ → Type*} [∀ n,Fintype (X n)] [∀ n,Nonempty (X n)]
    (f : ∀ n,X n → ℝ) (a : ℝ)
    (h : Tendsto (fun n => finite_mean (fun x => (f n x-a)^2)) atTop (𝓝 0)) :
    Tendsto (fun n => finite_mean (fun x => min (f n x) a)) atTop (𝓝 a) := by
  have z := mean_abs_of_square (fun n x => f n x-a) h
  have lo := (tendsto_const_nhds (f:=atTop) (x:=a)).sub z
  rw [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds
  · intro n
    calc a-finite_mean (fun x => |f n x-a|) = finite_mean (fun x => a-|f n x-a|) := by rw [mean_sub,finite_mean_const]
         _ ≤ _ := finite_mean_mono fun x =>
           le_min (by linarith [neg_abs_le (f n x-a)]) (by linarith [abs_nonneg (f n x-a)])
  · intro n
    exact (finite_mean_mono (fun x : X n => min_le_right (f n x) a)).trans_eq (finite_mean_const a)

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.mean_nonneg
#print axioms Green51BalancedOmissions.mean_abs_of_square
#print axioms Green51BalancedOmissions.mean_min_limit
