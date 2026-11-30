import Green47SquareDeficitCapacity

/-! The affine discriminant test supplies an explicit rational quadratic
evaluated on integers in the finite-exception disjunct of Green 47. -/

namespace Green47AffineQuadraticOutliers

open Filter Green47LocalSquareDeficit Green47ProgressionDeficits Polynomial

def labels (u v : ℤ) (A : Set ℕ) : Set ℤ := (fun a : ℕ => u*a+v) '' A

def localCondition (A : Set ℕ) : Prop := ∀ᶠ p : ℕ in atTop, p.Prime →
  Set.ncard ((fun a : ℕ => (a:ZMod p)) '' A) ≤ (p+1)/2

theorem transform (A : Set ℕ) (cap : localCondition A) (u v : ℤ) : capped (labels u v A) := by
  filter_upwards [cap] with p small
  intro pp
  let : NeZero p := ⟨pp.ne_zero⟩
  let F (x : ZMod p) := (u:ZMod p)*x+v
  let T := (fun a : ℕ => (a:ZMod p)) '' A
  have eq : (fun a : ℤ => (a:ZMod p)) '' labels u v A = F '' T := by
    unfold labels T
    rw [Set.image_image,Set.image_image]
    congr 1
    funext a; simp [F]
  rw [footprint,←Set.ncard_eq_toFinset_card,eq]
  exact (Set.ncard_image_le (s := T) (f := F) (Set.toFinite T)).trans (small pp)

noncomputable def model (u v : ℤ) : ℚ[X] := C (u:ℚ)⁻¹*(X^2-C (v:ℚ))

theorem degree_two {u : ℤ} (hu : u≠0) (v : ℤ) : (model u v).degree = 2 := by
  have unit : (u:ℚ)≠0 := by exact_mod_cast hu
  rw [model,degree_C_mul (inv_ne_zero unit),degree_sub_eq_left_of_degree_lt,degree_X_pow]
  · rfl
  · rw [degree_X_pow]
    exact degree_C_le.trans_lt (by decide)

theorem represented {u : ℤ} (hu : u≠0) (v : ℤ) (a : ℕ) :
    (∃ z : ℤ, (a:ℚ)=(model u v).eval (z:ℚ)) ↔ IsSquare (u*a+v) := by
  have nz : (u:ℚ)≠0 := by exact_mod_cast hu
  simp only [model,eval_mul,eval_C,eval_sub,eval_pow,eval_X,IsSquare]
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z,?_⟩
    field_simp [nz] at h
    have eq : (u:ℚ)*a+v=z*z := by nlinarith
    exact_mod_cast eq
  · rintro ⟨z,h⟩
    refine ⟨z,?_⟩
    have eq : (u:ℚ)*a+v=(z:ℚ)*z := by exact_mod_cast h
    field_simp [nz]; nlinarith

theorem transfer (A : Set ℕ) {u : ℤ} (hu : u≠0) (v : ℤ) {K : ℕ}
    (both : {d∈labels u v A | ¬IsSquare d}.Finite ∧ {d∈labels u v A | ¬IsSquare d}.ncard ≤ K) :
    (model u v).degree=2 ∧
      {a∈A | ¬∃ z : ℤ, (a:ℚ)=(model u v).eval (z:ℚ)}.Finite ∧
      {a∈A | ¬∃ z : ℤ, (a:ℚ)=(model u v).eval (z:ℚ)}.ncard ≤ K := by
  refine ⟨degree_two hu v,?_⟩
  let f (a : ℕ) := u*a+v
  have inj : Function.Injective f := by
    intro a b eq
    have e : (a:ℤ)=b := mul_left_cancel₀ hu (add_right_cancel eq)
    exact_mod_cast e
  let E := {a∈A | ¬∃ z : ℤ, (a:ℚ)=(model u v).eval (z:ℚ)}
  have image : f '' E = {d∈labels u v A | ¬IsSquare d} := by
    ext x
    constructor
    · rintro ⟨a,⟨ha,bad⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,fun sq => bad ((represented hu v a).mpr sq)⟩
    · rintro ⟨⟨a,ha,rfl⟩,bad⟩
      exact ⟨a,⟨ha,fun z => bad ((represented hu v a).mp z)⟩,rfl⟩
  rw [←image,Set.finite_image_iff inj.injOn,Set.ncard_image_of_injective E inj] at both
  exact both

theorem explicit (A : Set ℕ) (cap : localCondition A) {u : ℤ} (hu : u≠0) (v : ℤ) (h : ℕ)
    (dense : meets (labels u v A) h) :
    (model u v).degree=2 ∧
      {a∈A | ¬∃ z : ℤ, (a:ℚ)=(model u v).eval (z:ℚ)}.Finite ∧
      {a∈A | ¬∃ z : ℤ, (a:ℚ)=(model u v).eval (z:ℚ)}.ncard +
        (Nat.digits 2 (h+1)).sum ≤ 2*(h+1) := by
  obtain ⟨deg,fin,size⟩ := transfer A hu v
    (Green47SquareDeficitCapacity.bound _ h (transform A cap u v) dense)
  refine ⟨deg,fin,?_⟩
  exact (Nat.add_le_add_right size _).trans_eq (Green47BinaryAnticodeLength.binary_formula _)

end Green47AffineQuadraticOutliers

#print axioms Green47AffineQuadraticOutliers.labels
#print axioms Green47AffineQuadraticOutliers.localCondition
#print axioms Green47AffineQuadraticOutliers.transform
#print axioms Green47AffineQuadraticOutliers.model
#print axioms Green47AffineQuadraticOutliers.degree_two
#print axioms Green47AffineQuadraticOutliers.represented
#print axioms Green47AffineQuadraticOutliers.transfer
#print axioms Green47AffineQuadraticOutliers.explicit
