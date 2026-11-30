import Green51UniformHistogramBounds

/-! # A square-root-scale rate for the entire empirical representation histogram -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green51UniformSliceSpectrum
namespace Green51UniformSliceConcentration
open scoped Classical Pointwise

theorem critical_rate {n s H : ℕ} (room : s≤Fintype.card (Cube n)) {K ε : ℝ} (pos : 0<ε)
    (size : (s:ℝ)^2≤K*(Fintype.card (Cube n):ℝ)) (cut : K≤ε*H) :
    let N : ℝ := Fintype.card (Cube n)
    ((all_failures n s (ε*N)).card:ℝ)/(slice n s).card≤
      (H+1:ℕ)*K*s/(ε^2*N) := by
  dsimp only
  let N : ℝ := Fintype.card (Cube n)
  have npos : 0<N := by dsimp [N];positivity
  have tail : (s:ℝ)^2≤ε*N*H := by
    calc _ ≤ K*N := size
         _ ≤ (ε*H)*N := mul_le_mul_of_nonneg_right cut npos.le
         _ = _ := by ring
  have init := finite_bound room (mul_pos pos npos) tail
  apply init.trans
  have smaller : ((s-1:ℕ):ℝ)≤ s := by exact_mod_cast Nat.sub_le s 1
  have nonneg : (0:ℝ)≤(s-1:ℕ) := by positivity
  have control := (sq_le_sq' (by linarith only [nonneg,smaller]) smaller).trans size
  change _≤(H+1:ℕ)*K*s/(ε^2*N)
  field_simp [ne_of_gt pos,ne_of_gt npos]
  change ((s-1:ℕ):ℝ)^2≤K*N at control
  nlinarith only [mul_le_mul_of_nonneg_left control (show (0:ℝ)≤ s by positivity)]

theorem critical_limit (s : ℕ→ℕ) {K ε : ℝ} (pos : 0<ε)
    (room : ∀ᶠ n in atTop, s n≤Fintype.card (Cube n))
    (size : ∀ᶠ n in atTop, (s n:ℝ)^2≤K*(Fintype.card (Cube n):ℝ))
    (sparse : Tendsto (fun n => (s n:ℝ)/(Fintype.card (Cube n):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => ((all_failures n (s n) (ε*(Fintype.card (Cube n):ℝ))).card:ℝ)/
      (slice n (s n)).card) atTop (𝓝 0) := by
  obtain ⟨H,hH⟩ := exists_nat_ge (K/ε)
  have cut : K≤ε*(H:ℝ) := by simpa [mul_comm] using (div_le_iff₀ pos).mp hH
  have bound := sparse.const_mul ((((H+1:ℕ):ℝ)*K)/ε^2)
  rw [mul_zero] at bound
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound
  · exact Eventually.of_forall fun n => by positivity
  filter_upwards [room,size] with n feasible small
  calc _ ≤ _ := critical_rate feasible pos small cut
       _ = _ := by ring

end Green51UniformSliceConcentration

#print axioms Green51UniformSliceConcentration.critical_rate
#print axioms Green51UniformSliceConcentration.critical_limit
