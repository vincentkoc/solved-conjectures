import Green33SquareOrderWindows

/-! Relative density among the orders immediately below the counting
bound, with the interval chosen separately at each square size. -/
namespace Green33TraceParity
open Finset Filter Green33AbelianDefect
open scoped Topology Classical

/-- At size k the choice H=k² in witness imposes no additional deficit condition. -/
def admits (k q:ℕ) : Prop := witness (k^2) k q

/-- The m candidate orders start at floor(v⁴/2)−m. -/
noncomputable def squareCandidates (v m:ℕ):ℕ:=
  ((range m).filter fun i=>admits (v^2) (v^4/2-m+i)).card

theorem square_candidates_bound {ε:ℝ} (ep:0<ε) :
    ∃ c:ℝ,0<c ∧ ∃ L:ℕ,∀ v m:ℕ,L ≤ v → L ≤ m → (m:ℝ)≤c*v →
      (squareCandidates v m:ℝ)≤ε*m := by
  obtain ⟨c,cp,L,cap⟩:=square_budget_windows ep
  refine ⟨c,cp,L,?_⟩
  intro v m big long small
  have subs:((range m).filter fun i=>admits (v^2) (v^4/2-m+i))⊆
      (range m).filter fun i=>witness (2*m+1) (v^2) (v^4/2-m+i) := by
    intro i hi
    obtain ⟨idx,G,g,f,d,A,full,size,order,_⟩:=mem_filter.mp hi
    apply mem_filter.mpr
    refine ⟨idx,G,g,f,d,A,full,size,order,?_⟩
    rw [show (v^2)^2=v^4 by ring]
    omega
  exact (Nat.cast_le.mpr (card_le_card subs)).trans (cap v m (v^4/2-m) big long small)

/-- For every growing window m(v)=o(v), the proportion of candidate orders
that actually support an ordinary two-basis of size v² in any finite abelian
group tends to zero as v tends to infinity. -/
theorem square_window_density (m:ℕ→ℕ) (long:Tendsto m atTop atTop)
    (small:Tendsto (fun v:ℕ=>(m v:ℝ)/v) atTop (𝓝 0)) :
    Tendsto (fun v:ℕ=>(squareCandidates v (m v):ℝ)/m v) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨c,cp,L,cap⟩:=square_candidates_bound (show 0<ε/2 by positivity)
  filter_upwards [eventually_ge_atTop (max 1 L),long.eventually_ge_atTop (max 1 L),
    small.eventually_lt_const cp] with v big large thin
  have vp:(0:ℝ)<v := by exact_mod_cast (show 0<v by omega)
  have mp:(0:ℝ) < m v := by exact_mod_cast (show 0 < m v by omega)
  have h:=cap v (m v) ((le_max_right ..).trans big) ((le_max_right ..).trans large)
    ((div_lt_iff₀ vp).mp thin).le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) mp.le)]
  apply (div_lt_iff₀ mp).mpr
  exact h.trans_lt (mul_lt_mul_of_pos_right (by linarith only [ep]) mp)

#print axioms square_candidates_bound
#print axioms square_window_density
end Green33TraceParity
