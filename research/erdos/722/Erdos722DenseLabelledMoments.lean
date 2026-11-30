import Erdos722DenseEmpiricalVariance
import Erdos722DenseGlobalSecondMoment
import Erdos722DenseOrbitRatio

/-! Pass from the two integer moment identities to a variance estimate
for the collision count with arbitrary positive normalization. -/

namespace Erdos722.DenseRegularCollisions
open Finset Equiv OddRegularPoisson
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I]

omit [Nonempty I] in
theorem normalized_count_mean (w : I → ℕ) (y : ℝ) :
    finiteMean (fun i => (w i:ℝ)/y) = ((∑ i, w i):ℕ) / ((Fintype.card I:ℝ)*y) := by
  unfold finiteMean
  push_cast
  rw [←sum_div]
  ring

omit [Nonempty I] in
theorem normalized_square_mean (w : I → ℕ) (y : ℝ) :
    finiteMean (fun i => ((w i:ℝ)/y)^2) = ((∑ i, (w i)^2):ℕ) / ((Fintype.card I:ℝ)*y^2) := by
  unfold finiteMean
  push_cast
  simp only [div_pow, ←sum_div]
  ring

theorem variance_from_counts (w : I → ℕ) {N M A C : ℕ} (Np : 0<N) (Mp : 0<M)
    (mean : M*(∑ i, w i)=A*Fintype.card I)
    (second : N*(∑ i, (w i)^2)≤(N*C+A)*(∑ i, w i)) {y : ℝ} (yp : 0<y) :
    let f := fun i => (w i:ℝ)/y
    let μ := finiteMean f
    finiteMean (fun i => (f i-μ)^2) ≤ μ^2*((M:ℝ)/N-1)+((C:ℝ)/y)*μ := by
  let f := fun i => (w i:ℝ)/y
  let μ := finiteMean f
  let F : ℝ := Fintype.card I
  let S : ℝ := ((∑ i, w i):ℕ)
  let B : ℝ := ((∑ i, (w i)^2):ℕ)
  have Fp : 0<F := by dsimp [F]; exact_mod_cast Fintype.card_pos
  have npos : 0<(N:ℝ) := by exact_mod_cast Np
  have mpos : 0<(M:ℝ) := by exact_mod_cast Mp
  have ma : (M:ℝ)*S=A*F := by dsimp only [S,F]; exact_mod_cast mean
  have sq : (N:ℝ)*B≤(N*(C:ℝ)+A)*S := by dsimp only [S,B]; exact_mod_cast second
  have av : μ=S/(F*y) := normalized_count_mean w y
  have mu : μ*(M*y)=(A:ℝ) := by
    rw [av]
    field_simp
    linarith
  have scaled : S=μ*(F*y) := (eq_div_iff (mul_pos Fp yp).ne').mp av |>.symm
  change finiteMean (fun i => (f i-finiteMean f)^2)≤_
  rw [variance_identity]
  change finiteMean (fun i => ((w i:ℝ)/y)^2)-μ^2≤μ^2*((M:ℝ)/N-1)+C/y*μ
  rw [normalized_square_mean]
  change B/(F*y^2)-μ^2≤_
  have bound : B/(F*y^2)≤μ^2*((M:ℝ)/N)+(C:ℝ)/y*μ := by
    apply (div_le_iff₀ (mul_pos Fp (sq_pos_of_pos yp))).mpr
    rw [←mu,scaled] at sq
    apply (mul_le_mul_iff_right₀ npos).mp
    calc
      _ ≤ (N*(C:ℝ)+μ*(M*y))*(μ*(F*y)) := sq
      _ = _ := by field_simp; ring
  linarith

#print axioms normalized_count_mean
#print axioms normalized_square_mean
#print axioms variance_from_counts
end
end Erdos722.DenseRegularCollisions
