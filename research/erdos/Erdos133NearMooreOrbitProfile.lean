import Erdos133InducedCayleyWalks

/-! A single induced abelian Cayley subgraph of positive density forces a
quadratic order deficit. The finite denominator also recovers the leading
coefficient of the classical symmetric multifibre bounds. -/

open Filter Topology Erdos133InducedCayleyWalks

namespace Erdos133NearMooreOrbitProfile

theorem fixed_density_order {π D N m : ℝ} (hm : 1 ≤ m) (hD : 0 ≤ D)
    (mass : 1 ≤ m*π) (hδ : 0 ≤ D^2-N)
    (capacity : π*D ≤ 1+(Real.sqrt 2+1-π)*Real.sqrt (D^2-N)) :
    N ≤ D^2-(max 0 (D-m)/((Real.sqrt 2+1)*m-1))^2 := by
  let z := Real.sqrt (D^2-N)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have m0 : 0 ≤ m := by linarith
  have c0 : 0 < (Real.sqrt 2+1)*m-1 := by
    have := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ Real.sqrt 2+1)
    linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)]
  change π*D ≤ 1+(Real.sqrt 2+1-π)*z at capacity
  have h : D-m ≤ ((Real.sqrt 2+1)*m-1)*z := by
    nlinarith only [mul_le_mul_of_nonneg_left capacity m0,
      mul_le_mul_of_nonneg_right mass hD,mul_le_mul_of_nonneg_right mass hz]
  have q : max 0 (D-m)/((Real.sqrt 2+1)*m-1) ≤ z := by
    apply (div_le_iff₀ c0).mpr
    rw [mul_comm]
    exact max_le (mul_nonneg c0.le hz) h
  have sq := mul_self_le_mul_self (div_nonneg (le_max_left _ _) c0.le) q
  dsimp [z] at sq
  nlinarith only [sq,Real.sq_sqrt hδ]

theorem fixed_index_bound {A V : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (e : A ↪ V) (S : Finset A) (bound : ∀ x,G.degree x ≤ d) (diam : G.diam=2)
    (rel : ∀ x y,(e x=e y ∨ G.Adj (e x) (e y)) ↔ y-x∈S)
    (m : ℝ) (hm : 1 ≤ m) (large : (Fintype.card V:ℝ) ≤ m*Fintype.card A) :
    (Fintype.card V:ℝ) ≤ ((d:ℝ)+1)^2-
      (max 0 ((d:ℝ)+1-m)/((Real.sqrt 2+1)*m-1))^2 := by
  let : Nonempty V := ⟨e 0⟩
  have pos : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  let π : ℝ := (Fintype.card A:ℝ)/Fintype.card V
  have mass : π*Fintype.card V=Fintype.card A := div_mul_cancel₀ _ pos.ne'
  have fraction : 1 ≤ m*π := by
    apply le_of_mul_le_mul_right (a:=(Fintype.card V:ℝ)) _ pos
    rw [one_mul,mul_assoc,mass]
    exact large
  have hδ : 0 ≤ ((d:ℝ)+1)^2-Fintype.card V := by
    rw [← Erdos133WalkDefectNorm.defect_rows _ _ (Erdos133PaddedAdjacency.row_sum G d) (e 0)]
    exact Finset.sum_nonneg fun y _ => sub_nonneg.mpr (Erdos133PaddedAdjacency.covers G d bound diam _ _)
  exact fixed_density_order hm (by positivity) fraction hδ
    (induced_density G d e S bound diam rel π mass)

theorem normalized_capacity {π D N : ℝ} (p : 0 ≤ π) (d : 0 < D)
    (h : π*D ≤ 1+(Real.sqrt 2+1-π)*Real.sqrt (D^2-N)) :
    π ≤ D⁻¹+(Real.sqrt 2+1)*Real.sqrt (1-N/D^2) := by
  have mod : 1-N/D^2=(D^2-N)/D^2 := by field_simp
  rw [mod,Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq d.le]
  apply le_of_mul_le_mul_right (a:=D) _ d
  have inv : D⁻¹*D=1 := inv_mul_cancel₀ d.ne'
  have z := Real.sqrt_nonneg (D^2-N)
  rw [add_mul,inv,mul_assoc,div_mul_cancel₀ _ d.ne']
  linarith [mul_nonneg p z]

theorem density_vanishes (π D N : ℕ → ℝ) (hπ : ∀ n,0 ≤ π n) (hD : ∀ n,0 < D n)
    (infty : Tendsto D atTop atTop) (optimal : Tendsto (fun n => N n/(D n)^2) atTop (𝓝 1))
    (cap : ∀ n,π n*D n ≤ 1+(Real.sqrt 2+1-π n)*Real.sqrt ((D n)^2-N n)) :
    Tendsto π atTop (𝓝 0) := by
  have inv := tendsto_inv_atTop_zero.comp infty
  have deficit : Tendsto (fun n => 1-N n/(D n)^2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub optimal
  have rad := (Real.continuous_sqrt.tendsto 0).comp deficit
  apply squeeze_zero hπ (fun n => normalized_capacity (hπ n) (hD n) (cap n))
  simpa only [Function.comp_def,Real.sqrt_zero,mul_zero,add_zero] using
    inv.add ((tendsto_const_nhds (x:=Real.sqrt 2+1)).mul rad)

end Erdos133NearMooreOrbitProfile
