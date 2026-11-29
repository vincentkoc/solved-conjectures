import Mathlib
import Mathlib.Topology.Sion

open Finset
open scoped BigOperators

namespace Green51CutGame

/-- If each distribution on tests has a pure response of cost at most a given
bound, one distribution on responses meets that bound on every test. -/
theorem simultaneous {R D : Type*} [Fintype R] [Fintype D] [Nonempty R]
    (M : R → D → ℝ) (δ : ℝ)
    (response : ∀ y ∈ stdSimplex ℝ D, ∃ r, ∑ d, y d * M r d ≤ δ) :
    ∃ x ∈ stdSimplex ℝ R, ∀ d, ∑ r, x r * M r d ≤ δ := by
  classical
  let r₀ := Classical.arbitrary R
  cases isEmpty_or_nonempty D with
  | inl h =>
    exact ⟨Pi.single r₀ 1, single_mem_stdSimplex ℝ _, fun d => isEmptyElim d⟩
  | inr h =>
    let d₀ := Classical.arbitrary D
    let f (x : R → ℝ) (y : D → ℝ) := ∑ r, x r * ∑ d, y d * M r d
    have right (x : R → ℝ) (y z : D → ℝ) (a b : ℝ) :
        f x (a • y + b • z) = a * f x y + b * f x z := by
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, mul_add]
      simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_assoc, mul_left_comm, mul_comm]
    have left (y : D → ℝ) (x z : R → ℝ) (a b : ℝ) :
        f (a • x + b • z) y = a * f x y + b * f z y := by
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
    have fy (y : D → ℝ) : Continuous fun x => f x y := by unfold f; fun_prop
    have fx (x : R → ℝ) : Continuous fun y => f x y := by unfold f; fun_prop
    obtain ⟨x,hx,y,hy,xy⟩ := Sion.exists_isSaddlePointOn (f := f)
      ⟨Pi.single r₀ 1,single_mem_stdSimplex ℝ _⟩ (convex_stdSimplex ℝ R)
      (isCompact_stdSimplex ℝ R) (fun y _ => (fy y).continuousOn.lowerSemicontinuousOn)
      (fun y _ => ConvexOn.quasiconvexOn ⟨convex_stdSimplex ℝ R,
        fun u _ v _ a b _ _ _ => le_of_eq (left y u v a b)⟩)
      (convex_stdSimplex ℝ D) ⟨Pi.single d₀ 1,single_mem_stdSimplex ℝ _⟩
      (isCompact_stdSimplex ℝ D) (fun x _ => (fx x).continuousOn.upperSemicontinuousOn)
      (fun x _ => ConcaveOn.quasiconcaveOn ⟨convex_stdSimplex ℝ D,
        fun u _ v _ a b _ _ _ => le_of_eq (right x u v a b).symm⟩)
    obtain ⟨r,hr⟩ := response y hy
    refine ⟨x,hx,fun d => ?_⟩
    have v := xy (Pi.single r 1) (single_mem_stdSimplex ℝ r)
      (Pi.single d 1) (single_mem_stdSimplex ℝ d)
    simpa [f, Pi.single_apply] using v.trans (show f (Pi.single r 1) y ≤ δ by
      simpa [f, Pi.single_apply] using hr)



/-- Integer multiplicities suffice to test every real probability vector. -/
theorem real_response {R D : Type*} [Fintype R] [Fintype D] [Nonempty R]
    (bad : R → Finset D) {δ : ℝ} (hδ : 0 ≤ δ)
    (integer : ∀ w : D → ℕ, ∃ r, (∑ d ∈ bad r, (w d : ℝ)) ≤ δ * ∑ d, (w d : ℝ))
    {y : D → ℝ} (hy : y ∈ stdSimplex ℝ D) :
    ∃ r, ∑ d ∈ bad r, y d ≤ δ := by
  classical
  obtain ⟨r₀,_,hmin⟩ := Finset.exists_min_image (univ : Finset R)
    (fun r => ∑ d ∈ bad r, y d) Finset.univ_nonempty
  use r₀
  by_contra! h
  obtain ⟨N,hN⟩ := exists_nat_gt ((Fintype.card D : ℝ) / ((∑ d ∈ bad r₀, y d) - δ))
  have large := (div_lt_iff₀ (sub_pos.mpr h)).mp hN
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  let w (d : D) := ⌊(N : ℝ) * y d⌋₊
  obtain ⟨r,hr⟩ := integer w
  have mass : ∑ d, (w d : ℝ) ≤ N := calc
    _ ≤ ∑ d, (N : ℝ) * y d := Finset.sum_le_sum fun d _ => Nat.floor_le (mul_nonneg hn (hy.1 d))
    _ = N := by rw [← Finset.mul_sum,hy.2,mul_one]
  have loss : (N : ℝ) * ∑ d ∈ bad r, y d ≤ ∑ d ∈ bad r, (w d : ℝ) + Fintype.card D := calc
    _ = ∑ d ∈ bad r, (N : ℝ)*y d := Finset.mul_sum ..
    _ ≤ ∑ d ∈ bad r, ((w d : ℝ)+1) :=
      Finset.sum_le_sum fun d _ => (Nat.lt_floor_add_one _).le
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact add_le_add_right (by exact_mod_cast Finset.card_le_univ (bad r)) _
  have mincost := mul_le_mul_of_nonneg_left (hmin r (mem_univ _)) hn
  have cost := hr.trans (mul_le_mul_of_nonneg_left mass hδ)
  linarith

end Green51CutGame

#print axioms Green51CutGame.simultaneous
#print axioms Green51CutGame.real_response
