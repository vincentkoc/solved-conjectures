import HosoyaRationalSquareClasses

/-! Independent choices of the two quadratic signs over each cubic automorphism. -/
open Polynomial Module
namespace Arxiv.«2211.10788».JointExclusion
open CubicFields CubicDensity

private def signMap {K : Type*} [Field K] [Algebra ℚ K] (d : ℤ) (g : K ≃ₐ[ℚ] K)
    (b : Bool) (z : Quad K d) : Quad K d :=
  ⟨g z.re, if b then g z.im else -(g z.im)⟩

private noncomputable def liftSign {K : Type*} [Field K] [Algebra ℚ K] (d : ℤ)
    (g : K ≃ₐ[ℚ] K) (b : Bool) : Quad K d ≃ₐ[ℚ] Quad K d where
  toFun := signMap d g b
  invFun := signMap d g.symm b
  left_inv z := by cases b <;> ext <;> simp [signMap]
  right_inv z := by cases b <;> ext <;> simp [signMap]
  map_mul' x y := by cases b <;> ext <;> (simp [signMap]; try ring)
  map_add' x y := by cases b <;> ext <;> (simp [signMap]; try ring)
  commutes' q := by
    change signMap d g b ⟨algebraMap ℚ K q,0⟩ = ⟨algebraMap ℚ K q,0⟩
    ext <;> simp [signMap]

private theorem liftSign_injective {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] (d : ℤ) :
    Function.Injective (fun (s : (K ≃ₐ[ℚ] K) × Bool) => liftSign d s.1 s.2) := by
  rintro ⟨g,b⟩ ⟨g',b'⟩ h
  have hg : g=g' := by
    ext x
    exact congrArg QuadraticAlgebra.re (DFunLike.congr_fun h (⟨x,0⟩ : Quad K d))
  subst g'
  have hs := congrArg QuadraticAlgebra.im (DFunLike.congr_fun h (⟨0,1⟩ : Quad K d))
  change (if b then g 1 else -g 1)=(if b' then g 1 else -g 1) at hs
  cases b <;> cases b' <;> first | rfl | norm_num at hs

abbrev Aut (K : Type*) [Field K] [Algebra ℚ K] := K ≃ₐ[ℚ] K

noncomputable def liftSigns (s : (Aut JointField × Bool) × Bool) : Aut Combined :=
  liftSign 11 (liftSign (-1) s.1.1 s.1.2) s.2

private theorem lifts_injective : Function.Injective liftSigns := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ eq
  have h : (liftSign (-1) a.1 a.2,b)=(liftSign (-1) a'.1 a'.2,b') :=
    liftSign_injective (K:=Imaginary) 11 eq
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  exact Prod.ext (liftSign_injective (K:=JointField) (-1) h₁) h₂

private instance joint_finite : FiniteDimensional ℚ JointField :=
  letI : IsSplittingField ℚ JointField (sourceCubic ℚ * scaledTarget ℚ) := tower_splitting
  IsSplittingField.finiteDimensional JointField (sourceCubic ℚ * scaledTarget ℚ)

instance combined_finite : FiniteDimensional ℚ Combined :=
  Module.finite_of_finrank_pos (by rw [combined_degree]; decide)

private lemma source_card : Nat.card ((Aut JointField × Bool) × Bool) = 72 := by
  rw [Nat.card_prod,Nat.card_prod,field_group_card]
  norm_num [Nat.card_eq_fintype_card]

theorem liftSigns_bijective : Function.Bijective liftSigns := by
  classical
  have hi : Nat.card ((Aut JointField × Bool) × Bool) ≤ Nat.card (Aut Combined) :=
    Nat.card_le_card_of_injective _ lifts_injective
  have hj : Nat.card (Aut Combined) ≤ Nat.card (Combined →ₐ[ℚ] Combined) :=
    Nat.card_le_card_of_injective _ AlgEquiv.coe_toAlgHom_injective
  have hk := card_algHom_le_finrank ℚ Combined Combined
  rw [combined_degree] at hk
  have e : Nat.card ((Aut JointField × Bool) × Bool) = Nat.card (Aut Combined) :=
    le_antisymm hi ((hj.trans hk).trans_eq source_card.symm)
  let _ := Fintype.ofFinite ((Aut JointField × Bool) × Bool)
  let _ := Fintype.ofFinite (Aut Combined)
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨lifts_injective,by simpa only [Nat.card_eq_fintype_card] using e⟩

theorem combined_galois : IsGalois ℚ Combined := by
  apply IsGalois.of_card_aut_eq_finrank
  rw [combined_degree,←Nat.card_congr (Equiv.ofBijective liftSigns liftSigns_bijective),source_card]

#print axioms liftSigns_bijective
#print axioms combined_galois

abbrev Signs := (Aut JointField × Bool) × Bool

theorem map_base (s : Signs) (x : JointField) :
    liftSigns s (algebraMap JointField Combined x) = algebraMap JointField Combined (s.1.1 x) := by
  rcases s with ⟨⟨g,b⟩,e⟩
  change signMap 11 (liftSign (-1) g b) e ⟨⟨x,0⟩,0⟩ = ⟨⟨g x,0⟩,0⟩
  ext <;> simp [signMap,liftSign]


private lemma liftSign_base {K : Type*} [Field K] [Algebra ℚ K] (d : ℤ) (g : K ≃ₐ[ℚ] K)
    (b : Bool) (x : K) :
    liftSign d g b (algebraMap K (Quad K d) x) = algebraMap K (Quad K d) (g x) := by
  change signMap d g b ⟨x,0⟩ = ⟨g x,0⟩
  ext <;> simp [signMap]

private lemma omega_square {K : Type*} [Field K] (d : ℤ) :
    (QuadraticAlgebra.omega : Quad K d)^2 = algebraMap K (Quad K d) (d:K) := by
  rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_mk]
  rfl

private lemma omega_fixed {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    (d : ℤ) (g : K ≃ₐ[ℚ] K) (b : Bool) :
    liftSign d g b QuadraticAlgebra.omega = QuadraticAlgebra.omega ↔ b=true := by
  cases b
  · constructor
    · intro eq
      have h := congrArg QuadraticAlgebra.im eq
      change -g 1 = 1 at h
      norm_num at h
    · intro h; cases h
  · simp only [iff_true, eq_self]
    change signMap d g true ⟨0,1⟩ = ⟨0,1⟩
    simp [signMap]

noncomputable def imaginaryRoot : Combined :=
  algebraMap Imaginary Combined QuadraticAlgebra.omega
noncomputable def elevenRoot : Combined := QuadraticAlgebra.omega

theorem imaginary_sq : imaginaryRoot^2 = -1 := by
  rw [imaginaryRoot,←map_pow,omega_square]
  norm_num

theorem eleven_sq : elevenRoot^2 = 11 := by
  rw [elevenRoot,omega_square]
  exact map_ofNat _ 11

theorem fixes_imaginary (s : Signs) :
    liftSigns s imaginaryRoot=imaginaryRoot ↔ s.1.2=true := by
  rcases s with ⟨⟨g,b⟩,e⟩
  let u : Imaginary := QuadraticAlgebra.omega
  have eq := liftSign_base (K:=Imaginary) 11 (liftSign (-1) g b) e u
  constructor
  · intro h
    exact (omega_fixed (-1) g b).mp ((algebraMap Imaginary Combined).injective (eq.symm.trans h))
  · intro h
    exact eq.trans (congrArg (algebraMap Imaginary Combined) ((omega_fixed (-1) g b).mpr h))

theorem fixes_eleven (s : Signs) :
    liftSigns s elevenRoot=elevenRoot ↔ s.2=true := omega_fixed _ _ _

#print axioms map_base
#print axioms imaginary_sq
#print axioms eleven_sq
#print axioms fixes_imaginary
#print axioms fixes_eleven

end Arxiv.«2211.10788».JointExclusion
