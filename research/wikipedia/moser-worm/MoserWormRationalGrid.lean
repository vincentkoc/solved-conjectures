import MoserWormPolygonalTrace
import MoserWormNearTests

/-! Rounding an anchored trace on a square integer lattice. -/

set_option pp.fullNames true

namespace MoserWorm.RationalTests

open MoserWorm.FiniteTests

abbrev Lattice := Fin 2 → ℤ

noncomputable def embed (z : Lattice) : Plane := WithLp.toLp 2 (fun i => (z i : ℝ))

noncomputable def rounded (m : ℕ) (x : Plane) : Lattice :=
  fun i => ⌊(m : ℝ)^2 * x i⌋

def normSq (z : Lattice) : ℤ := z 0 ^ 2 + z 1 ^ 2

theorem square_norm (z : Lattice) : ‖embed z‖^2 = (normSq z : ℝ) := by
  have h := EuclideanSpace.dist_sq_eq (embed z) 0
  simpa [embed, normSq, Fin.sum_univ_two, Real.dist_eq, sq_abs] using h

theorem rounding_error (m : ℕ) (x : Plane) :
    dist (embed (rounded m x)) ((m:ℝ)^2 • x) ≤ 2 := by
  let a := embed (rounded m x)
  let b := (m:ℝ)^2 • x
  have coord (i : Fin 2) : dist (a i) (b i) ≤ 1 := by
    change dist ((⌊(m:ℝ)^2 * x i⌋:ℤ):ℝ) ((m:ℝ)^2 * x i) ≤ 1
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [Int.floor_le ((m:ℝ)^2*x i),Int.lt_floor_add_one ((m:ℝ)^2*x i)]
  have h := EuclideanSpace.dist_sq_eq a b
  rw [Fin.sum_univ_two] at h
  change dist a b ≤ 2
  nlinarith [sq_le_sq' (by linarith [dist_nonneg (x := a 0) (y := b 0)]) (coord 0),
    sq_le_sq' (by linarith [dist_nonneg (x := a 1) (y := b 1)]) (coord 1), dist_nonneg (x := a) (y := b)]

theorem embed_sub (z w : Lattice) : embed (z-w) = embed z - embed w := by
  ext i
  change ((z i - w i : ℤ) : ℝ) = (z i:ℝ) - (w i:ℝ)
  push_cast
  rfl

theorem adjacent_rounding {m : ℕ} (hm : 0 < m) (f : Trace) (k : Fin m) :
    ‖embed (rounded m (f.path (sample m k.succ)) -
      rounded m (f.path (sample m k.castSucc)))‖ ≤ (m:ℝ)+4 := by
  let x := f.path (sample m k.succ)
  let y := f.path (sample m k.castSucc)
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hd : dist x y ≤ 1 / (m:ℝ) := by
    simpa [x,y,sample_step] using f.lip.dist_le_mul (sample m k.succ) (sample m k.castSucc)
  rw [embed_sub, ← dist_eq_norm]
  change dist (embed (rounded m x)) (embed (rounded m y)) ≤ _
  have h := dist_triangle4 (embed (rounded m x)) ((m:ℝ)^2 • x) ((m:ℝ)^2 • y) (embed (rounded m y))
  have hscaled : dist ((m:ℝ)^2 • x) ((m:ℝ)^2 • y) ≤ m := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← dist_eq_norm]
    calc
      _ ≤ (m:ℝ)^2 * (1 / m) := mul_le_mul_of_nonneg_left hd (sq_nonneg _)
      _ = _ := by field_simp
  have h₁ := rounding_error m x
  have h₂ := rounding_error m y
  rw [dist_comm] at h₂
  linarith

noncomputable def scale (m : ℕ) : ℝ := ((m:ℝ)*((m:ℝ)+4))⁻¹

theorem scaled_sample {m : ℕ} (hm : 0 < m) (x : Plane) (hx : ‖x‖ ≤ 1) :
    dist (scale m • embed (rounded m x)) x ≤ 6/(m:ℝ) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hs : 0 ≤ scale m := by unfold scale; positivity
  have ha : 1-scale m*(m:ℝ)^2 = 4/((m:ℝ)+4) := by
    unfold scale
    field_simp
    ring
  have h₁ : dist (scale m • embed (rounded m x)) (scale m • ((m:ℝ)^2 • x)) ≤ scale m*2 := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (rounding_error m x) hs
  have h₂ : dist (scale m • ((m:ℝ)^2 • x)) x ≤ 4/((m:ℝ)+4) := by
    rw [dist_comm, dist_eq_norm, smul_smul]
    conv_lhs => arg 1; lhs; rw [← one_smul ℝ x]
    rw [← sub_smul, ha, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (mul_one _)
  refine (dist_triangle _ (scale m • ((m:ℝ)^2 • x)) _).trans ((add_le_add h₁ h₂).trans ?_)
  unfold scale
  field_simp
  nlinarith

end MoserWorm.RationalTests

#print axioms MoserWorm.RationalTests.adjacent_rounding
#print axioms MoserWorm.RationalTests.scaled_sample
