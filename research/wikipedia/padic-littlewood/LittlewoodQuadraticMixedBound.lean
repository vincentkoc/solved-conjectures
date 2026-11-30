import LittlewoodPellApproximation

/-! Every real root of a genuine integer quadratic satisfies the logarithmic mixed bound. -/
noncomputable section
open Filter Real
namespace LittlewoodConjecture.QuadraticPell

private def HasApproximants (p : ℕ) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∃ n : ℕ, N < n ∧ Real.log n * mixed p α n ≤ C

private theorem rational_approximants (p : ℕ) (u : ℤ) {v : ℕ} (hv : 0 < v) :
    HasApproximants p ((u:ℝ)/v) := by
  refine ⟨0,le_rfl,fun N => ⟨v*(N+1),?_,?_⟩⟩
  · calc N < 1*(N+1) := by omega
         _ ≤ _ := Nat.mul_le_mul_right _ hv
  · have val : ((v*(N+1):ℕ):ℝ)*((u:ℝ)/v) = (((N+1:ℕ):ℤ)*u:ℤ) := by
      push_cast
      field_simp
    unfold mixed
    have iz (z : ℤ) : distToNearestInt (z:ℝ) = 0 := by simp [distToNearestInt]
    rw [val,iz,mul_zero,mul_zero]

private theorem affine_approximants {p c : ℕ} (hp : p.Prime) (hc : 0<c) {d : ℤ}
    (hd : 0≤d) (A B : ℤ) : HasApproximants p (surd A B c d) := by
  by_cases square : IsSquare d
  · obtain ⟨t,ht⟩ := square
    have hroot : Real.sqrt (d:ℝ) = (|t|:ℤ) := by
      rw [ht,Int.cast_mul,←sq,Real.sqrt_sq_eq_abs,Int.cast_abs]
    have ident : surd A B c d = ((A+B*|t|:ℤ):ℝ)/c := by
      simp only [surd,hroot,Int.cast_add,Int.cast_mul]
    rw [ident]
    exact rational_approximants _ _ hc
  · have nz : d≠0 := by rintro rfl; exact square ⟨0,by simp⟩
    exact surd_approximants hp hc (lt_of_le_of_ne hd (Ne.symm nz)) square A B

private theorem positive_quadratic {p : ℕ} (hp : p.Prime) (α : ℝ) (a b c : ℤ) (ha : 0 < a)
    (eqn : (a:ℝ)*α^2+(b:ℝ)*α+c=0) : HasApproximants p α := by
  let D := b^2-4*a*c
  let v := (2*a).natAbs
  have den : (v:ℤ)=2*a := Int.natAbs_of_nonneg (by positivity)
  have V : (v:ℝ)=2*(a:ℝ) := by
    simpa only [Int.cast_natCast,Int.cast_mul,Int.cast_ofNat] using congrArg (fun t : ℤ => (t:ℝ)) den
  have hpv : 0<v := Int.natAbs_pos.mpr (by positivity)
  have disc : (2*(a:ℝ)*α+b)^2 = (D:ℝ) := by
    dsimp [D]
    push_cast
    linear_combination 4*(a:ℝ)*eqn
  have D0 : 0≤D := by exact_mod_cast (disc ▸ sq_nonneg (2*(a:ℝ)*α+b))
  have root : Real.sqrt (D:ℝ) = |2*(a:ℝ)*α+b| := by rw [←disc,Real.sqrt_sq_eq_abs]
  have rep (sign : ℤ) (hs : 2*(a:ℝ)*α+b=(sign:ℝ)*Real.sqrt (D:ℝ)) :
      α=surd (-b) sign v D := by
    unfold surd
    apply (eq_div_iff (by exact_mod_cast hpv.ne' : (v:ℝ)≠0)).mpr
    rw [V,Int.cast_neg]
    linarith
  by_cases h : 0 ≤ 2*(a:ℝ)*α+b
  · rw [rep 1 (by rw [root,abs_of_nonneg h];simp)]
    exact affine_approximants hp hpv D0 _ _
  · rw [rep (-1) (by rw [root,abs_of_neg (lt_of_not_ge h)];simp)]
    exact affine_approximants hp hpv D0 _ _

theorem quadratic_approximants {p : ℕ} (hp : p.Prime) (α : ℝ) (a b c : ℤ) (ha : a ≠ 0)
    (eqn : (a:ℝ)*α^2+(b:ℝ)*α+c=0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      Real.log n * (n * padicNorm p n * distToNearestInt (n*α)) ≤ C := by
  rcases lt_or_gt_of_ne ha with h|h
  · apply positive_quadratic hp α (-a) (-b) (-c) (by omega)
    push_cast
    linarith
  · exact positive_quadratic hp α a b c h eqn

theorem original_quadratic {p : ℕ} (hp : p.Prime) (α : ℝ) (a b c : ℤ) (ha : a ≠ 0)
    (eqn : (a:ℝ)*α^2+(b:ℝ)*α+c=0) :
    atTop.liminf (fun n : ℕ ↦ n * padicNorm p n * distToNearestInt (n*α)) = 0 := by
  obtain ⟨_,_,h⟩ := quadratic_approximants hp α a b c ha eqn
  exact liminf_of_approximants (mixed_nonneg _ _) h

-- Check the literal unrestricted upstream type. The proofs above use its distance definition.
#check (@LittlewoodConjecture.padic_littlewood_conjecture :
  ∀ (α : ℝ) (p : ℕ), p.Prime →
    atTop.liminf (fun n : ℕ ↦ n * padicNorm p n * distToNearestInt (n*α)) = 0)

#print axioms LittlewoodConjecture.QuadraticPell.quadratic_approximants
#print axioms LittlewoodConjecture.QuadraticPell.original_quadratic
end LittlewoodConjecture.QuadraticPell
