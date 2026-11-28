import HosoyaCubicRootAction
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Norm.Defs

/-! Rational square classes in the joint Hosoya splitting field. -/
open Polynomial Module
namespace Arxiv.«2211.10788».JointExclusion
open CubicFields CubicDensity

abbrev Disc := QuadraticAlgebra ℚ (-15) 0
private instance : Fact (∀ r : ℚ, r^2 ≠ -15 + 0*r) := ⟨by intro r h; nlinarith [sq_nonneg r]⟩

private theorem square_coordinates {K : Type*} [Field K] [CharZero K] {d x : K} (hd : d ≠ 0) :
    IsSquare (algebraMap K (QuadraticAlgebra K d 0) x) ↔ IsSquare x ∨ IsSquare (x/d) := by
  constructor
  · rintro ⟨z,h⟩
    have re := congrArg QuadraticAlgebra.re h
    have im := congrArg QuadraticAlgebra.im h
    simp at re im
    have xy : z.re*z.im=0 := by linear_combination -(1/2:K)*im
    rcases mul_eq_zero.mp xy with hx|hy
    · right
      refine ⟨z.im, (div_eq_iff hd).mpr ?_⟩
      rw [hx] at re
      linear_combination re
    · left
      refine ⟨z.re,?_⟩
      simpa [hy] using re
  · rintro (⟨z,h⟩|⟨z,h⟩)
    · exact ⟨algebraMap K _ z,by rw [h,map_mul]⟩
    · refine ⟨⟨0,z⟩,?_⟩
      have eq := (div_eq_iff hd).mp h
      ext <;> simp [eq,mul_comm,mul_left_comm]

private theorem discr_root : ∃ z : JointField, z^2 = -15 := by
  let f := algebraMap ℚ JointField
  let P : Cubic ℚ := ⟨1,0,-3,3⟩
  have pa : P.a≠0 := by norm_num [P]
  have ap : P.toPoly=sourceCubic ℚ := by simp [P,Cubic.toPoly,sourceCubic,map_ofNat];ring
  have spl : (P.toPoly.map f).Splits := by
    rw [ap]
    simpa [f,sourceCubic,Polynomial.map_ofNat] using source_split
  obtain ⟨x,y,z,roots⟩ := (Cubic.splits_iff_roots_eq_three (φ:=f) pa).mp spl
  have h := Cubic.discr_eq_prod_three_roots (φ:=f) pa roots
  norm_num [P,f,Cubic.discr,map_ofNat] at h
  refine ⟨((x-y)*(x-z)*(y-z))/3,?_⟩
  linear_combination -(1/9:JointField)*h

private lemma joint_finrank : Module.finrank ℚ JointField=18 := by
  let : IsSplittingField ℚ JointField (sourceCubic ℚ*scaledTarget ℚ) := tower_splitting
  exact (IsSplittingField.algEquiv JointField (sourceCubic ℚ*scaledTarget ℚ)).toLinearEquiv.finrank_eq.trans joint_splitting_degree

/-- The rational square classes that become squares in the joint cubic splitting field. -/
theorem rational_square_classes (q : ℚ) :
    IsSquare (algebraMap ℚ JointField q) ↔ IsSquare q ∨ IsSquare (q/(-15)) := by
  obtain ⟨z,hz⟩ := discr_root
  let e : Disc →ₐ[ℚ] JointField := QuadraticAlgebra.lift ⟨z,by simpa [Algebra.smul_def,pow_two] using hz⟩
  let : Algebra Disc JointField := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ Disc JointField := IsScalarTower.of_algebraMap_eq fun r => (e.commutes r).symm
  let : IsSplittingField ℚ JointField (sourceCubic ℚ*scaledTarget ℚ) := tower_splitting
  let : FiniteDimensional ℚ JointField := IsSplittingField.finiteDimensional JointField (sourceCubic ℚ*scaledTarget ℚ)
  let : FiniteDimensional Disc JointField := Module.Finite.of_restrictScalars_finite ℚ Disc JointField
  have deg := Module.finrank_mul_finrank ℚ Disc JointField
  rw [joint_finrank,QuadraticAlgebra.finrank_eq_two] at deg
  have nine : Module.finrank Disc JointField = 9 := by omega
  rw [←square_coordinates (K:=ℚ) (by norm_num : (-15:ℚ)≠0)]
  rw [IsScalarTower.algebraMap_apply ℚ Disc JointField q]
  constructor
  · rintro ⟨v,hv⟩
    let x := algebraMap ℚ Disc q
    change algebraMap Disc JointField x=v*v at hv
    by_cases h0 : x=0
    · change IsSquare x
      simp [h0]
    have eq := congrArg (Algebra.norm Disc) hv
    rw [Algebra.norm_algebraMap,nine,map_mul] at eq
    refine ⟨Algebra.norm Disc v / x^4, ?_⟩
    change x = _
    field_simp [h0]
    linear_combination eq
  · rintro ⟨v,hv⟩
    change algebraMap ℚ Disc q=v*v at hv
    exact ⟨algebraMap Disc JointField v,(congrArg (algebraMap Disc JointField) hv).trans (map_mul _ _ _)⟩

#print axioms rational_square_classes

abbrev Quad (K : Type*) [Field K] (d : ℤ) := QuadraticAlgebra K (d:K) 0

private lemma rational_nonsquare (d : ℤ) (hd : d = -1 ∨ d = 11 ∨ d = -11) :
    ¬ IsSquare (d:JointField) := by
  have h : (d:JointField) = algebraMap ℚ JointField (d:ℚ) := by simp
  rw [h,rational_square_classes]
  rcases hd with rfl|rfl|rfl <;> norm_num [Rat.isSquare_iff]

private theorem squareFact {K : Type*} [Field K] {d : ℤ} (h : ¬IsSquare (d:K)) :
    Fact (∀ r : K, r^2 ≠ (d:K)+0*r) := ⟨by
  intro r eq
  exact h ⟨r,by simpa [pow_two] using eq.symm⟩⟩

abbrev Imaginary := Quad JointField (-1)
instance imaginary_nonsquare_fact : Fact (∀ r : JointField, r^2 ≠ ((-1:ℤ):JointField)+0*r) :=
  squareFact (rational_nonsquare _ (Or.inl rfl))

private theorem eleven_nonsquare : ¬IsSquare (11:Imaginary) := by
  have h : (11:Imaginary) = algebraMap JointField Imaginary 11 := (map_ofNat (algebraMap JointField Imaginary) 11).symm
  rw [h,square_coordinates (by norm_num : ((-1:ℤ):JointField)≠0)]
  push Not
  constructor
  · simpa using rational_nonsquare 11 (Or.inr (Or.inl rfl))
  · rw [show (11:JointField)/((-1:ℤ):JointField) = -11 by norm_num]
    simpa using rational_nonsquare (-11) (Or.inr (Or.inr rfl))

abbrev Combined := Quad Imaginary 11
instance combined_nonsquare_fact : Fact (∀ r : Imaginary, r^2 ≠ ((11:ℤ):Imaginary)+0*r) :=
  squareFact (by simpa using eleven_nonsquare)

theorem combined_degree : Module.finrank ℚ Combined = 72 := by
  have m := Module.finrank_mul_finrank ℚ JointField Imaginary
  have n := Module.finrank_mul_finrank ℚ Imaginary Combined
  rw [joint_finrank, QuadraticAlgebra.finrank_eq_two] at m
  rw [←m, QuadraticAlgebra.finrank_eq_two] at n
  omega

#print axioms combined_degree

end Arxiv.«2211.10788».JointExclusion
