import Green51MovingDensityObstruction

/-! # Finite-set witnesses at inverse dimension density -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles
namespace Green51DensityRadiusBound
open scoped Classical

theorem attained (n : ℕ) {α : ℝ} (hα : α≤1) :
    ∃ A : Finset (Cube n),α≤(A.dens:ℝ) ∧
    maxCosetDim (ZMod 2) (Cube n) (↑(A+A):Set (Cube n))=Green51.guaranteedMaxCosetDim n α := by
  classical
  let S : Set ℕ := {d | ∃ A : Finset (Cube n),∃ _ : α≤(A.dens:ℝ),
    maxCosetDim (ZMod 2) (Cube n) (↑(A+A):Set (Cube n))=d}
  have nonempty : S.Nonempty := ⟨_,univ,by simpa using hα,rfl⟩
  obtain ⟨A,den,eqn⟩ := Nat.sInf_mem nonempty
  exact ⟨A,den,eqn⟩

theorem polynomial_density_sets : ∃ c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∃ A : Finset (Cube n),1/(n:ℝ)≤(A.dens:ℝ) ∧
      c*Real.log n*Real.sqrt n ≤ ((n-maxCosetDim (ZMod 2) (Cube n) (↑(A+A):Set (Cube n)):ℕ):ℝ) := by
  obtain ⟨c,q,cp,qp,q1,unif⟩ := uniform_density_codimension
  have inv : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨c,cp,?_⟩
  filter_upwards [unif,(tendsto_order.mp inv).2 q qp,eventually_gt_atTop 0] with n good small pos
  have hi : 1/(n:ℝ)≤q := small.le
  have gap := good (1/n) (by positivity) hi
  obtain ⟨A,den,eqn⟩ := attained n (hi.trans q1.le)
  refine ⟨A,den,?_⟩
  rw [eqn]
  simpa only [one_div,inv_inv,min_self] using gap

end Green51DensityRadiusBound

#print axioms Green51DensityRadiusBound.attained
#print axioms Green51DensityRadiusBound.polynomial_density_sets
