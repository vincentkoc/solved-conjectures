import HallSquareWindowLevels

/-! Classification of finite signed gap limits on the scale of the square root parameter. -/
open Filter Set
open scoped Topology
namespace Hall.NearSquareGaps

noncomputable def scale (a : ℤ) : ℝ := Real.sqrt ((a : ℝ)^3)

theorem scale_lim {a : ℕ → ℤ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => scale (a n)) atTop atTop := by
  exact Real.tendsto_sqrt_atTop.comp ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
    (tendsto_intCast_atTop_atTop.comp ha))

theorem level_limit (a x y : ℕ → ℤ) (L : ℝ) (ha : Tendsto a atTop atTop)
    (window : ∀ᶠ n in atTop, 100*|x n-(a n)^2|^3 ≤ (a n)^2)
    (hne : ∀ᶠ n in atTop, (y n)^2 ≠ (x n)^3)
    (limit : Tendsto (fun n => (((y n)^2-(x n)^3 : ℤ) : ℝ)/scale (a n)) atTop (𝓝 L)) :
    ∃ k : ℤ, 0 < k ∧ 27*L^2=8*(k : ℝ)^3 := by
  classical
  let D (n : ℕ) := (y n)^2-(x n)^3
  let T (n : ℕ) := (D n : ℝ)/scale (a n)
  change Tendsto T atTop (𝓝 L) at limit
  obtain ⟨M,hM⟩ := exists_nat_gt (L^2)
  have large := ha.eventually_ge_atTop (max 4 (10000*(M : ℤ)))
  have bounds := (limit.pow 2).eventually_lt_const hM
  let S (n : ℕ) (k : ℤ) : Prop :=
    0 < k ∧ k ≤ 27*(M : ℤ) ∧ 27*(D n-k^2)^2=8*(a n)^3*k^3
  have levels : ∀ᶠ n in atTop, ∃ k, S n k := by
    filter_upwards [window,hne,large,bounds] with n hw hn haM hT
    have ha4 : 4 ≤ a n := (le_max_left ..).trans haM
    have hon : 10000*(M : ℤ) ≤ a n := (le_max_right ..).trans haM
    have pos : 0 < (a n : ℝ) := by exact_mod_cast (by omega : 0 < a n)
    have den : 0 < scale (a n) := Real.sqrt_pos_of_pos (by positivity)
    have sq : scale (a n)^2=(a n : ℝ)^3 := Real.sq_sqrt (by positivity)
    change ((D n : ℝ)/scale (a n))^2 < (M : ℝ) at hT
    rw [div_pow,div_lt_iff₀ (sq_pos_of_pos den),sq] at hT
    have intBound : (D n)^2 ≤ (M : ℤ)*(a n)^3 := by exact_mod_cast hT.le
    have eq : (a n)^2+(x n-(a n)^2)=x n := by ring

    obtain ⟨k,hk,bnd,id⟩ := finite_levels (a n) (x n-(a n)^2) (y n) M ha4 hw (by simpa only [eq] using hn)
      (by simpa only [eq] using intBound) hon
    rw [eq] at id
    refine ⟨k,hk,?_,id⟩
    have : k ≤ k^3 := by
      nlinarith [mul_nonneg (show 0 ≤ k-1 by omega) (show 0 ≤ k^2+k by positivity)]
    omega
  let K (n : ℕ) := if h : ∃ k, S n k then h.choose else 0
  have props : ∀ᶠ n in atTop, S n (K n) := levels.mono fun n h => by
    dsimp [K]
    rw [dif_pos h]
    exact h.choose_spec
  have correction : Tendsto (fun n => ((K n : ℝ)^2)/scale (a n)) atTop (𝓝 0) := by
    apply tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := (27*(M : ℝ))^2)
    · exact Eventually.of_forall (fun _ => sq_nonneg _)
    · filter_upwards [props] with n hn
      exact pow_le_pow_left₀ (by exact_mod_cast hn.1.le) (by exact_mod_cast hn.2.1) 2
    · exact scale_lim ha
  have lim := (tendsto_const_nhds (x := (27 : ℝ))).mul ((limit.sub correction).pow 2)
  let values := (Finset.Icc (1 : ℤ) (27*(M : ℤ))).image (fun k : ℤ => 8*(k : ℝ)^3)
  have closed : IsClosed (values : Set ℝ) := values.finite_toSet.isClosed
  have mem : 27*(L-0)^2 ∈ values := by
    apply closed.mem_of_tendsto lim
    filter_upwards [props,large] with n hn haM
    have pos : 0 < (a n : ℝ) := by exact_mod_cast (show (0 : ℤ) < a n by
      have := (le_max_left ..).trans haM; omega)
    have den : scale (a n) ≠ 0 := (Real.sqrt_pos_of_pos (by positivity)).ne'
    have sq : scale (a n)^2=(a n : ℝ)^3 := Real.sq_sqrt (by positivity)
    refine Finset.mem_image.mpr ⟨K n,Finset.mem_Icc.mpr ⟨by have := hn.1; omega,hn.2.1⟩,?_⟩
    change 8*(K n : ℝ)^3=27*((D n : ℝ)/scale (a n)-(K n : ℝ)^2/scale (a n))^2
    rw [← sub_div,div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero 2 den),sq]
    have eq : 27*((D n : ℝ)-(K n : ℝ)^2)^2=8*(a n : ℝ)^3*(K n : ℝ)^3 := by
      exact_mod_cast hn.2.2
    linarith only [eq]
  obtain ⟨k,hk,id⟩ := Finset.mem_image.mp mem
  exact ⟨k,by have := (Finset.mem_Icc.mp hk).1; omega,by simpa using id.symm⟩

#print axioms Hall.NearSquareGaps.scale_lim
#print axioms Hall.NearSquareGaps.level_limit
end Hall.NearSquareGaps
