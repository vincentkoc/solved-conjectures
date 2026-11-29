import Green35SidonGreenBound
import Green35SidonUnordered

/-! Cilleruelo–Ruzsa–Vinuesa's iterated lower bound implies a limit along every sparse cap. -/
namespace Green35Sidon
open Filter Green35Polynomial
open scoped Topology

noncomputable def score (g n : ℕ) : ℝ := (extremal g n:ℝ)^2/((g:ℝ)*n)

private theorem score_le (g n : ℕ) : score g n ≤ B := by
  by_cases hp : 0<(g:ℝ)*n
  · rw [score,div_le_iff₀ hp]
    simpa only [mul_assoc] using extremal_green_upper g n
  · have eq : (g:ℝ)*n=0 := le_antisymm (le_of_not_gt hp) (by positivity)
    simp only [score,eq,div_zero]
    exact inv_nonneg.mpr green_positive.le

/-- The squared normalized extremum converges to the reciprocal Green constant
for every growing cap with growing length per unit of cap. The only analytical
lower input is the fixed-cap lower assertion. -/
theorem sparse_score_limit (fixed : FixedLower B) {g n : ℕ → ℕ}
    (hg : Tendsto g atTop atTop) (hn : Tendsto (fun j => n j / g j) atTop atTop) :
    Tendsto (fun j => score (g j) (n j)) atTop (𝓝 B) := by
  have bp : 0<B := inv_pos.mpr green_positive
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨c,ac,cb⟩ := exists_between (max_lt ha bp)
    obtain ⟨G,D,h⟩ := (fixedLower_iff_sparseLower B).mp fixed c ((le_max_right ..).trans_lt ac) cb
    filter_upwards [tendsto_atTop.1 hg (max G 1),tendsto_atTop.1 hn (max D 1)] with j gj nj
    have gp : 0<g j := (le_max_right ..).trans gj
    change max D 1 ≤ n j / g j at nj
    have np : 0<n j := ((le_max_right ..).trans nj).trans (Nat.div_le_self ..)
    have en := h (g j) (n j) ((le_max_left ..).trans gj)
      ((Nat.le_div_iff_mul_le gp).mp ((le_max_left ..).trans nj))
    apply ((le_max_left ..).trans_lt ac).trans_le
    rw [score,le_div_iff₀ (show 0<(g j:ℝ)*n j by positivity)]
    simpa only [mul_assoc] using en
  · intro c hc
    exact Eventually.of_forall fun j => (score_le _ _).trans_lt hc

/-- Conversely, testing every sparse sequence recovers all uniform thresholds. -/
theorem fixedLower_iff_all_sparse :
    FixedLower B ↔ ∀ g n : ℕ → ℕ, Tendsto g atTop atTop →
      Tendsto (fun j => n j / g j) atTop atTop →
      Tendsto (fun j => score (g j) (n j)) atTop (𝓝 B) := by
  refine ⟨fun f _ _ => sparse_score_limit f,?_⟩
  intro limits
  apply (fixedLower_iff_sparseLower B).mpr
  intro c hc cb
  by_contra! fail
  choose g n hg hn bad using fun j : ℕ => fail (j+1) (j+1)
  have gp (j) : 0<g j := by have := hg j;omega
  have low (j) : j+1≤n j / g j := (Nat.le_div_iff_mul_le (gp j)).mpr (hn j)
  have grows : Tendsto g atTop atTop := tendsto_atTop.mpr fun k =>
    (eventually_ge_atTop k).mono fun j hj => hj.trans ((Nat.le_succ j).trans (hg j))
  have long : Tendsto (fun j => n j/g j) atTop atTop := tendsto_atTop.mpr fun k =>
    (eventually_ge_atTop k).mono fun j hj => hj.trans ((Nat.le_succ j).trans (low j))
  obtain ⟨j,hj⟩ := ((tendsto_order.mp (limits g n grows long)).1 c cb).exists
  have np : 0<n j := (show 0<n j/g j by have := low j;omega).trans_le (Nat.div_le_self ..)
  have pos : 0<(g j:ℝ)*n j := by have := gp j;positivity
  rw [score,lt_div_iff₀ pos] at hj
  have := bad j
  linarith only [hj,this]

/-- The usual normalization by the square root has limit `sqrt B`. -/
theorem sparse_card_limit (fixed : FixedLower B) {g n : ℕ → ℕ}
    (hg : Tendsto g atTop atTop) (hn : Tendsto (fun j => n j / g j) atTop atTop) :
    Tendsto (fun j => (extremal (g j) (n j):ℝ)/Real.sqrt ((g j:ℝ)*n j))
      atTop (𝓝 (Real.sqrt B)) := by
  simpa only [score,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] using
    (sparse_score_limit fixed hg hn).sqrt

/-- The lower iterated limit appearing in Theorem 1.4 of Cilleruelo–Ruzsa–Vinuesa,
with their ordered convention and with the unit-interval constant in Green 35 notation. -/
def IteratedLower : Prop :=
  Tendsto (fun g : ℕ => liminf (fun n : ℕ =>
    (extremal g n:ℝ)/Real.sqrt ((g:ℝ)*n)) atTop) atTop (𝓝 (Real.sqrt B))

theorem fixedLower_of_iterated (known : IteratedLower) : FixedLower B := by
  intro c hc cb
  have lt := Real.sqrt_lt_sqrt hc.le cb
  have large := (tendsto_order.mp known).1 (Real.sqrt c) lt
  obtain ⟨g,low,gp⟩ := (large.and (eventually_gt_atTop (0:ℕ))).exists
  have nonneg (n : ℕ) : 0 ≤ (extremal g n:ℝ)/Real.sqrt ((g:ℝ)*n) := by positivity
  have good := eventually_lt_of_lt_liminf low (isBoundedUnder_of ⟨0,nonneg⟩)
  refine ⟨g,gp,?_⟩
  filter_upwards [good,eventually_gt_atTop (0:ℕ)] with n hn np
  have den : 0 < Real.sqrt ((g:ℝ)*n) := by positivity
  have mass := (lt_div_iff₀ den).mp hn
  calc c*(g:ℝ)*n = (Real.sqrt c * Real.sqrt ((g:ℝ)*n))^2 := by
         rw [mul_pow,Real.sq_sqrt hc.le,Real.sq_sqrt (by positivity)];ring
       _ ≤ _ := pow_le_pow_left₀ (by positivity) mass.le _

/-- Every finite extremum for the even ordered cap is attained by a set satisfying
the exact upstream unordered predicate, and is maximal over all such sets. -/
theorem b2_extremal (g n : ℕ) :
    (∃ A ⊆ Finset.range n, Erdos158.B2 g (A : Set ℕ) ∧ A.card=extremal (2*g) n) ∧
    ∀ A ⊆ Finset.range n, Erdos158.B2 g (A : Set ℕ) → A.card≤extremal (2*g) n := by
  obtain ⟨A,fit,cap,size⟩ := extremal_attained (2*g) n
  exact ⟨⟨A,fit,(b2_iff_ordered ..).mpr cap,size⟩,
    fun T sub bound => le_extremal sub ((b2_iff_ordered ..).mp bound)⟩

/-- For the upstream unordered multiplicity budget the limiting coefficient is
`sqrt (2*B)` when size is divided by `sqrt (g*n)`. -/
theorem sparse_b2_limit (known : IteratedLower) {g n : ℕ → ℕ}
    (hg : Tendsto g atTop atTop) (hn : Tendsto (fun j => n j / g j) atTop atTop) :
    Tendsto (fun j => (extremal (2*g j) (n j):ℝ)/Real.sqrt ((g j:ℝ)*n j))
      atTop (𝓝 (Real.sqrt (2*B))) := by
  have grows : Tendsto (fun j => 2*g j) atTop atTop := tendsto_atTop.mpr fun k =>
    (tendsto_atTop.mp hg k).mono fun j h => by omega
  have long : Tendsto (fun j => n j / (2*g j)) atTop atTop := by
    apply tendsto_atTop.mpr;intro D
    filter_upwards [tendsto_atTop.mp hn (2*D),tendsto_atTop.mp hg 1] with j hj gp
    change 2*D≤n j/g j at hj
    have he := (Nat.le_div_iff_mul_le (by omega : 0<g j)).mp hj
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith only [he])
  have conv := (sparse_card_limit (fixedLower_of_iterated known) grows long).const_mul (Real.sqrt 2)
  rw [Real.sqrt_mul (by norm_num : 0≤(2:ℝ)) B]
  convert conv using 1
  ext j
  push_cast
  rw [mul_assoc (2:ℝ),Real.sqrt_mul (by norm_num : 0≤(2:ℝ))]
  have ne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_div_div,←mul_div_assoc,mul_div_cancel₀ _ ne]

#print axioms IteratedLower
#print axioms fixedLower_of_iterated
#print axioms b2_extremal
#print axioms sparse_b2_limit
#print axioms score
#print axioms sparse_score_limit
#print axioms fixedLower_iff_all_sparse
#print axioms sparse_card_limit
end Green35Sidon
