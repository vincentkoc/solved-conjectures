import Green51IndependentPrefixComparison
import Green51DominatedWindowSums

/-! # Polynomially weighted error over every prefix of the stopping time -/

open scoped Pointwise

open Filter Finset
open Green51FibreBalance Green51PowerOrbitOptima Green51SparseOrbitCounts Green51CubicStoppingTimes
open scoped Classical Topology BigOperators

namespace Green51SparseCoverTime

noncomputable def before (f : ℕ → ℝ) (s b : ℕ) : ℝ := if b<s then f (s-1-b) else 0

theorem before_sum (f : ℕ → ℝ) (s : ℕ) : (∑' b,before f s b)=∑ k∈range s,f k := by
  rw [tsum_eq_sum (s:=range s) (fun k hk => by
    simp [before,show ¬k<s from fun lt => hk (mem_range.mpr lt)])]
  refine Eq.trans ?_ (sum_range_reflect f s)
  apply sum_congr rfl
  intro k hk
  simp [before,mem_range.mp hk]

theorem weight_summable (d : ℕ) : Summable (fun b : ℕ => (b:ℝ)^d*(3*rate b)) := by
  have h := (summable_pow_mul_geometric_of_norm_lt_one d (r:=(1/2:ℝ)) (by norm_num)).mul_left 3
  apply h.congr
  intro b
  simp only [rate,one_div_pow]
  ring

theorem weighted_halves (f : ℕ → ℕ → ℝ) (s : ℕ → ℕ)
    (converges : ∀ δ>0,∀ᶠ i in atTop,∀ n,|f i n| < δ)
    (above : ∀ i b,|f i (s i+b)| ≤ 2*rate b)
    (below : ∀ i b,b ≤ s i → |f i (s i-b)| ≤ rate b) (d : ℕ) :
    Tendsto (fun i => ∑' b : ℕ,(b:ℝ)^d*(|f i (s i+b)|+before (fun n => |f i n|) (s i) b))
      atTop (𝓝 0) := by
  let h := fun i b => |f i (s i+b)|+before (fun n => |f i n|) (s i) b
  have pos (i b) : 0 ≤ h i b := by
    dsimp [h,before]
    split_ifs <;> positivity
  have small (b : ℕ) : Tendsto (fun i => h i b) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun x hx => Eventually.of_forall (fun i => hx.trans_le (pos i b)),?_⟩
    intro x hx
    filter_upwards [converges _ (half_pos hx)] with i hi
    have u := hi (s i+b)
    have l := hi (s i-1-b)
    dsimp only [h,before]
    split_ifs <;> linarith
  have cap (i b) : h i b ≤ 3*rate b := by
    have u := above i b
    have p := (unit_rate b).1
    dsimp only [h,before]
    split_ifs with lt
    · have l := below i (b+1) (by omega)
      rw [show s i-(b+1)=s i-1-b by omega,rate_add] at l
      have le := mul_le_mul_of_nonneg_left (unit_rate 1).2 p.le
      linarith
    · linarith
  have each (b : ℕ) : Tendsto (fun i => (b:ℝ)^d*h i b) atTop (𝓝 0) := by
    simpa only [mul_zero] using (small b).const_mul ((b:ℝ)^d)
  have bound : ∀ᶠ i : ℕ in atTop,∀ b : ℕ,‖(b:ℝ)^d*h i b‖ ≤ (b:ℝ)^d*(3*rate b) := by
    apply Eventually.of_forall
    intro i b
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (pos i b))]
    exact mul_le_mul_of_nonneg_left (cap i b) (by positivity)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (weight_summable d) each bound

universe u

theorem weighted_discrepancy {K : ℕ → Type u} [∀ i,Field (K i)] [∀ i,Fintype (K i)]
    [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)]
    (m e : ℕ → ℕ) (z : ∀ i,ℕ → K i) (grow : Tendsto m atTop atTop)
    (hm : ∀ i,2 ≤ m i) (dim : ∀ i,Fintype.card (K i)=2^m i)
    (thin : Tendsto (fun i => ((orbit (K i) (2^(e i+m i)-3)).card:ℝ)/Fintype.card (K i))
      atTop (𝓝 0)) (d : ℕ) :
    let f := fun i => discrepancy (z i) (m i) (e i)
    let s := fun i => middle (population (K i) (m i) (e i))
    Tendsto (fun i => ∑' b : ℕ,(b:ℝ)^d*(|f i (s i+b)|+before (fun n => |f i n|) (s i) b))
      atTop (𝓝 0) := by
  apply weighted_halves _ _ (fun _ pos => uniform_independent m e z grow hm dim thin pos)
  · exact fun i b => (discrepancy_window (hm i) (dim i) (z i) (e i) b).1
  · exact fun i b => (discrepancy_window (hm i) (dim i) (z i) (e i) b).2

end Green51SparseCoverTime

#print axioms Green51SparseCoverTime.before
#print axioms Green51SparseCoverTime.before_sum
#print axioms Green51SparseCoverTime.weight_summable
#print axioms Green51SparseCoverTime.weighted_halves
#print axioms Green51SparseCoverTime.weighted_discrepancy
