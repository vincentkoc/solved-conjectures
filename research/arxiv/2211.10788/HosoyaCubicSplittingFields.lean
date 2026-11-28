import HosoyaDicksonDivisorTests
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Tactic

/-! Local separation of the Hosoya source and target cubic splitting fields. -/
namespace Arxiv.«2211.10788».CubicFields
open Polynomial

private instance : Fact (Nat.Prime 353) := ⟨by norm_num⟩

private lemma red_zero (x : ℤ_[353]) : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [←RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton,PadicInt.norm_lt_one_iff_dvd]

/-- Source polynomial of the degree-three Dickson test. -/
noncomputable def sourceCubic (R : Type*) [CommRing R] : R[X] := X^3-3*X+3

private lemma lift_simple (a : ℕ) (root : (a:ZMod 353)^3-3*a+3=0)
    (simple : 3*(a:ZMod 353)^2-3 ≠ 0) :
    ∃ x : ℤ_[353], x^3-3*x+3=0 ∧ PadicInt.toZMod x=a := by
  let F := sourceCubic ℤ
  have val : F.aeval (a:ℤ_[353])=(a:ℤ_[353])^3-3*a+3 := by simp [F,sourceCubic,map_ofNat]
  have deriv : F.derivative.aeval (a:ℤ_[353])=3*(a:ℤ_[353])^2-3 := by
    simp [F,sourceCubic,derivative_mul,map_ofNat]
  have small : ‖F.aeval (a:ℤ_[353])‖ < 1 := (red_zero _).mp (by
    rw [val]; simpa only [map_add,map_mul,map_sub,map_pow,map_natCast,map_ofNat] using root)
  have unit : ‖F.derivative.aeval (a:ℤ_[353])‖=1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    by_contra! h
    have z := (red_zero _).mpr h
    rw [deriv] at z
    exact simple (by simpa only [map_sub,map_pow,map_ofNat,map_mul,map_natCast] using z)
  have ineq : ‖F.aeval (a:ℤ_[353])‖ < ‖F.derivative.aeval (a:ℤ_[353])‖^2 := by simpa [unit] using small
  obtain ⟨x,hx,near,_,_⟩ := hensels_lemma ineq
  refine ⟨x,by simpa [F,sourceCubic,map_ofNat] using hx,?_⟩
  rw [unit] at near
  have red := (red_zero _).mpr near
  simpa only [map_sub,map_natCast,sub_eq_zero] using red

private def residues : Fin 3 → ℕ := ![207,231,268]

private lemma source_splits : (sourceCubic ℚ_[353]).Splits := by
  classical
  have good : ∀ i : Fin 3, (residues i : ZMod 353)^3-3*residues i+3=0 ∧
      3*(residues i : ZMod 353)^2-3≠0 := by decide +kernel
  choose x root red using (fun i : Fin 3 => lift_simple _ (good i).1 (good i).2)
  have degree : (sourceCubic ℚ_[353]).natDegree=3 := by unfold sourceCubic; compute_degree!
  have nonzero : sourceCubic ℚ_[353] ≠ 0 := by intro h; simp [h] at degree
  let y (i : Fin 3) : ℚ_[353] := x i
  have roots (i : Fin 3) : y i ∈ (sourceCubic ℚ_[353]).roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots nonzero,IsRoot.def]
    simp only [sourceCubic,eval_add,eval_sub,eval_pow,eval_X,eval_mul,eval_ofNat]
    have h := congrArg (algebraMap ℤ_[353] ℚ_[353]) (root i)
    simpa only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero,PadicInt.algebraMap_apply,y] using h
  have distinct : Function.Injective y := by
    intro i j eq
    have ex : x i=x j := Subtype.ext eq
    have er := congrArg PadicInt.toZMod ex
    rw [red i,red j] at er
    exact (show Function.Injective (fun i : Fin 3 => (residues i : ZMod 353)) by decide +kernel) er
  have card := Fintype.card_le_of_injective (fun i : Fin 3 => (⟨y i,roots i⟩ :
      {a // a ∈ (sourceCubic ℚ_[353]).roots.toFinset})) (fun i j e => distinct (congrArg (fun a : {z : ℚ_[353] // z ∈ (sourceCubic ℚ_[353]).roots.toFinset} => a.val) e))
  rw [splits_iff_card_roots]
  apply le_antisymm (card_roots' _)
  rw [degree]
  have lower : 3 ≤ (sourceCubic ℚ_[353]).roots.toFinset.card := by simpa using card
  exact lower.trans (Multiset.toFinset_card_le _)

/-- The monic integral target after scaling the variable by 11. -/
noncomputable def scaledTarget (R : Type*) [CommRing R] : R[X] := X^3-363*X-3267

private lemma target_no_root (y : ℚ_[353]) : y^3-363*y-3267≠0 := by
  intro eq
  have bound : ‖y‖ ≤ 1 := by
    by_contra! big
    have h₁ : ‖(363:ℚ_[353])‖ ≤ 1 := PadicInt.norm_le_one (363:ℤ_[353])
    have h₂ : ‖(3267:ℚ_[353])‖ ≤ 1 := PadicInt.norm_le_one (3267:ℤ_[353])
    have e : y^3=363*y+3267 := by linear_combination eq
    have h : ‖y‖^3 ≤ ‖y‖ := calc
      ‖y‖^3 = ‖363*y+3267‖ := by rw [←norm_pow,e]
      _ ≤ max ‖363*y‖ ‖(3267:ℚ_[353])‖ := Padic.nonarchimedean _ _
      _ ≤ ‖y‖ := by rw [norm_mul]; exact max_le (by nlinarith [norm_nonneg y]) (h₂.trans big.le)
    nlinarith [mul_lt_mul_of_pos_right big (by positivity : 0 < ‖y‖^2),sq_nonneg (‖y‖-1)]
  let z : ℤ_[353] := ⟨y,bound⟩
  have ez : z^3-363*z-3267=0 := by
    apply Subtype.ext
    exact eq
  have red := congrArg PadicInt.toZMod ez
  simp only [map_sub,map_pow,map_mul,map_ofNat,map_zero] at red
  exact (show ∀ t : ZMod 353, t^3-363*t-3267≠0 by decide +kernel) _ red

/-- The target cubic stays irreducible after adjoining all three source roots. -/
theorem target_irreducible_over_source :
    Irreducible (scaledTarget (sourceCubic ℚ).SplittingField) := by
  have spl : ((sourceCubic ℚ).map (algebraMap ℚ ℚ_[353])).Splits := by
    simpa only [sourceCubic,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_ofNat] using source_splits
  let f := Polynomial.SplittingField.lift (sourceCubic ℚ) spl
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : (scaledTarget (sourceCubic ℚ).SplittingField).natDegree=3 := by unfold scaledTarget;compute_degree!
    simp [h]
  · intro x hx
    have e : x^3-363*x-3267=0 := by simpa [scaledTarget,IsRoot.def,eval_ofNat] using hx
    apply target_no_root (f x)
    simpa only [map_sub,map_pow,map_mul,map_ofNat,map_zero] using congrArg f e

private lemma depressed_splits {F : Type*} [Field F] [CharZero F] (a b r d : F)
    (root : r^3+a*r+b=0) (disc : d^2 = -4*a^3-27*b^2) (d0 : d≠0) :
    (X^3 + C a*X + C b : F[X]).Splits := by
  have identity : (3*r^2+a)^2*(-3*r^2-4*a)=d^2 := by
    rw [disc]
    linear_combination -27*(r^3+a*r-b)*root
  have denom : 3*r^2+a≠0 := by
    intro eq
    rw [eq] at identity
    simp at identity
    exact (pow_ne_zero 2 d0) identity.symm
  let w := d/(3*r^2+a)
  have ws : w^2= -3*r^2-4*a := by
    dsimp [w]
    rw [div_pow,div_eq_iff (pow_ne_zero 2 denom)]
    linear_combination -identity
  let v := (-r+w)/2
  let t := (-r-w)/2
  have coeff : v+t= -r := by dsimp [v,t];ring
  have prod : v*t=r^2+a := by dsimp [v,t];linear_combination -ws/4
  have eq : (X^3+C a*X+C b : F[X]) = (X-C r)*(X-C v)*(X-C t) := by
    have cp := congrArg (C : F →+* F[X]) prod
    have cs := congrArg (C : F →+* F[X]) coeff
    have cr := congrArg (C : F →+* F[X]) root
    simp only [map_pow,map_add,map_neg,map_mul,map_zero] at cp cs cr
    linear_combination -(X-C r)*cp + X*(X-C r)*cs + cr
  rw [eq]
  exact ((Splits.X_sub_C r).mul (Splits.X_sub_C v)).mul (Splits.X_sub_C t)

private lemma source_discriminant :
    ∃ d : (sourceCubic ℚ).SplittingField, d^2=(-135) := by
  let K := (sourceCubic ℚ).SplittingField
  let f := algebraMap ℚ K
  let P : Cubic ℚ := ⟨1,0,-3,3⟩
  have pa : P.a≠0 := by norm_num [P]
  have ap : P.toPoly=sourceCubic ℚ := by simp [P,Cubic.toPoly,sourceCubic,map_ofNat];ring
  have spl : (P.toPoly.map f).Splits := by rw [ap];exact Polynomial.SplittingField.splits (sourceCubic ℚ)
  obtain ⟨x,y,z,roots⟩ := (Cubic.splits_iff_roots_eq_three (φ:=f) pa).mp spl
  have h := Cubic.discr_eq_prod_three_roots (φ:=f) pa roots
  refine ⟨(x-y)*(x-z)*(y-z),?_⟩
  norm_num [P,Cubic.discr,map_ofNat] at h
  exact h.symm

/-- Over the source splitting field, all three target roots are obtained
by adjoining just one of them; the resulting extension has degree three. -/
theorem target_relative_degree :
    let K := (sourceCubic ℚ).SplittingField
    Module.finrank K (scaledTarget K).SplittingField = 3 := by
  let K := (sourceCubic ℚ).SplittingField
  let P := scaledTarget K
  let E := AdjoinRoot P
  have irr : Irreducible P := target_irreducible_over_source
  let : Fact (Irreducible P) := ⟨irr⟩
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have deg : P.natDegree=3 := by dsimp [P,scaledTarget];compute_degree!
  let : Module.Finite K E := Module.Finite.of_basis (AdjoinRoot.powerBasisAux irr.ne_zero)
  have dim : Module.finrank K E=3 := by
    change Module.finrank K (K[X] ⧸ Ideal.span {P})=3
    rw [finrank_quotient_span_eq_natDegree,deg]
  obtain ⟨d,discr⟩ := source_discriminant
  let g := algebraMap K E
  let r := AdjoinRoot.root P
  have hr : r^3+(-363:E)*r+(-3267)=0 := by
    have eq : (AdjoinRoot.mk P) (X^3-363*X-3267)=0 := AdjoinRoot.mk_self (f:=P)
    simp only [map_sub,map_pow,map_ofNat,map_mul,AdjoinRoot.mk_X] at eq
    dsimp only [r];linear_combination eq
  have hd : (847*g d)^2 = -4*(-363:E)^3-27*(-3267)^2 := by
    have eq := congrArg g discr
    rw [map_neg,map_ofNat,map_pow] at eq
    linear_combination 847^2*eq
  have nz : 847*g d ≠ 0 := by intro z;rw [z] at hd;norm_num at hd
  have spl : (P.map g).Splits := by
    have pe : P.map g = X^3+C (-363:E)*X+C (-3267:E) := by
      simp [P,scaledTarget,Polynomial.map_ofNat,map_ofNat];ring
    rw [pe];exact depressed_splits (-363:E) (-3267) r (847*g d) hr hd nz
  let h := Polynomial.SplittingField.lift P spl
  have upper := LinearMap.finrank_le_finrank_of_injective (f:=h.toLinearMap) h.injective
  have lower := irr.natDegree_dvd_finrank (Polynomial.SplittingField.splits P)
  change Module.finrank K P.SplittingField=3
  apply le_antisymm (upper.trans dim.le)
  exact deg ▸ Nat.le_of_dvd Module.finrank_pos lower

private lemma source_irreducible : Irreducible (sourceCubic ℚ) := by
  let f := sourceCubic ℤ
  have monic : f.Monic := by dsimp [f,sourceCubic];monicity!
  have Z : Irreducible f := by
    apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) f monic
    have h : f.map (Int.castRingHom (ZMod 2))=sourceCubic (ZMod 2) := by simp [f,sourceCubic,Polynomial.map_ofNat]
    rw [h]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have deg : (sourceCubic (ZMod 2)).natDegree=3 := by unfold sourceCubic;compute_degree!
      simp [deg]
    · intro x
      simp only [sourceCubic,IsRoot.def,eval_add,eval_sub,eval_pow,eval_mul,eval_X,eval_ofNat]
      exact (by decide +kernel : ∀ t : ZMod 2, t^3-3*t+3 ≠ 0) x
  have eq : f.map (algebraMap ℤ ℚ)=sourceCubic ℚ := by simp [f,sourceCubic,Polynomial.map_ofNat]
  rw [←eq]
  exact (monic.irreducible_iff_irreducible_map_fraction_map).mp Z

/-- The source splitting field is a degree-six extension of the rationals. -/
theorem source_degree : Module.finrank ℚ (sourceCubic ℚ).SplittingField=6 := by
  classical
  let f := sourceCubic ℚ
  let K := f.SplittingField
  have irr : Irreducible f := source_irreducible
  have deg : f.natDegree=3 := by dsimp [f,sourceCubic];compute_degree!
  have splits := Polynomial.SplittingField.splits f
  let : Fact ((f.map (algebraMap ℚ K)).Splits) := ⟨splits⟩
  have three : 3 ∣ Module.finrank ℚ K := deg ▸ irr.natDegree_dvd_finrank splits
  obtain ⟨d,disc⟩ := source_discriminant
  let q : ℚ[X] := X^2+135
  have dq : q.natDegree=2 := by dsimp [q];compute_degree!
  have iq : Irreducible q := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by simp [dq])
    intro x h
    simp only [q,IsRoot.def,eval_add,eval_pow,eval_X,eval_ofNat] at h
    nlinarith [sq_nonneg x]
  have sq : (q.map (algebraMap ℚ K)).Splits := by
    have eq : q.map (algebraMap ℚ K)=(X-C d)*(X-C (-d)) := by
      have h := congrArg (C : K →+* K[X]) disc
      simp only [map_pow,map_neg,map_ofNat] at h
      simp only [q,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_ofNat,map_neg]
      linear_combination h
    rw [eq];exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  have two : 2 ∣ Module.finrank ℚ K := dq ▸ iq.natDegree_dvd_finrank sq
  have upper := Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective f K)
  rw [Polynomial.Gal.card_of_separable irr.separable,Nat.card_eq_fintype_card,
    Fintype.card_perm] at upper
  have roots : Fintype.card (f.rootSet K)=3 := (card_rootSet_eq_natDegree (K:=K) irr.separable splits).trans deg
  rw [roots] at upper
  have up : Module.finrank ℚ K ≤ 6 := upper
  have pos := Module.finrank_pos (R:=ℚ) (M:=K)
  change Module.finrank ℚ K=6;omega

/-- The splitting field of the product of the two rational cubics has degree 18. -/
theorem joint_splitting_degree :
    Module.finrank ℚ (sourceCubic ℚ * scaledTarget ℚ).SplittingField = 18 := by
  let K := (sourceCubic ℚ).SplittingField
  let L := (scaledTarget K).SplittingField
  let : Algebra ℚ K := Polynomial.SplittingField.instAlgebra (sourceCubic ℚ)
  let : IsSplittingField ℚ K (sourceCubic ℚ) := IsSplittingField.splittingField (sourceCubic ℚ)
  have mapped : (scaledTarget ℚ).map (algebraMap ℚ K) = scaledTarget K := by
    simp [scaledTarget, Polynomial.map_ofNat]
  let : IsSplittingField K L ((scaledTarget ℚ).map (algebraMap ℚ K)) := by
    rw [mapped]
    dsimp only [L]
    infer_instance
  have nz : scaledTarget ℚ ≠ 0 := by
    have d : (scaledTarget ℚ).natDegree = 3 := by unfold scaledTarget; compute_degree!
    intro h
    simp [h] at d
  let : IsSplittingField ℚ L (sourceCubic ℚ * scaledTarget ℚ) :=
    IsSplittingField.mul (K := K) L _ _ source_irreducible.ne_zero nz
  have same := (IsSplittingField.algEquiv L (sourceCubic ℚ * scaledTarget ℚ)).toLinearEquiv.finrank_eq
  rw [←same, ←Module.finrank_mul_finrank ℚ K L]
  change Module.finrank ℚ (sourceCubic ℚ).SplittingField * Module.finrank K (scaledTarget K).SplittingField = 18
  rw [source_degree, target_relative_degree]

/-- Substitution preserving the unscaled Dickson preimage equation. -/
theorem target_eval_scale {R : Type*} [CommRing R] (y : R) :
    (scaledTarget R).eval (11*y) = 121*(11*y^3-33*y-27) := by
  simp [scaledTarget, eval_ofNat]
  ring

/-- Finite-field comparison before specializing to a prime modulus. -/
theorem cubic_roots_iff {F : Type*} [Field F] (h11 : (11:F) ≠ 0) :
    ((∃ x : F, x^3-3*x+3=0) ∧ (∀ y : F, 11*y^3-33*y-27 ≠ 0)) ↔
      ((∃ x, (sourceCubic F).IsRoot x) ∧ (∀ y, ¬ (scaledTarget F).IsRoot y)) := by
  have hn : (121:F) ≠ 0 := by
    have h : (121:F) = 11*11 := by norm_num
    rw [h]
    exact mul_ne_zero h11 h11
  have scale (y:F) : (scaledTarget F).IsRoot (11*y) ↔ 11*y^3-33*y-27 = 0 := by
    rw [IsRoot.def, target_eval_scale, mul_eq_zero, or_iff_right hn]
  simp only [sourceCubic, IsRoot.def, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_ofNat]
  constructor
  · rintro ⟨h, hy⟩
    refine ⟨h, fun z hz => hy (z/11) ((scale _).mp ?_)⟩
    have eq : 11*(z/11) = z := by field_simp
    rwa [eq]
  · rintro ⟨h, hy⟩
    exact ⟨h, fun y ey => (hy (11*y)) ((scale _).mpr ey)⟩

/-- The ambient rational Galois group has 18 elements. -/
theorem joint_group_order : Nat.card (sourceCubic ℚ * scaledTarget ℚ).Gal = 18 := by
  change Nat.card ((sourceCubic ℚ * scaledTarget ℚ).SplittingField ≃ₐ[ℚ] (sourceCubic ℚ * scaledTarget ℚ).SplittingField) = 18
  let f := sourceCubic ℚ * scaledTarget ℚ
  let : Algebra ℚ f.SplittingField := Polynomial.SplittingField.instAlgebra f
  let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
  let : IsGalois ℚ f.SplittingField := { to_isSeparable := inferInstance, to_normal := Normal.of_isSplittingField f }
  change Nat.card (f.SplittingField ≃ₐ[ℚ] f.SplittingField) = 18
  rw [IsGalois.card_aut_eq_finrank]
  exact joint_splitting_degree

/-- Exactly two automorphisms over the source splitting field move every target root. -/
theorem relative_root_free_count :
    let K := (sourceCubic ℚ).SplittingField
    let L := (scaledTarget K).SplittingField
    Nat.card {σ : L ≃ₐ[K] L // ∀ z : L, (scaledTarget L).IsRoot z → σ z ≠ z} = 2 := by
  classical
  let K := (sourceCubic ℚ).SplittingField
  let L := (scaledTarget K).SplittingField
  let f := scaledTarget K
  let G := L ≃ₐ[K] L
  have ir : Irreducible f := target_irreducible_over_source
  have deg : f.natDegree=3 := by dsimp [f,scaledTarget]; compute_degree!
  have split := Polynomial.SplittingField.splits f
  have mapped : f.map (algebraMap K L) = scaledTarget L := by simp [f,scaledTarget,Polynomial.map_ofNat]
  rw [mapped] at split
  have rank : Module.finrank K L=3 := target_relative_degree
  let simple := Subalgebra.isSimpleOrder_of_finrank_prime K L (rank ▸ Nat.prime_three)
  have iff (σ : G) : (∀ z : L, (scaledTarget L).IsRoot z → σ z ≠ z) ↔ σ ≠ 1 := by
    constructor
    · intro h e
      have d : (scaledTarget L).natDegree=3 := by rw [←mapped,natDegree_map];exact deg
      obtain ⟨z, hz⟩ := split.exists_eval_eq_zero (degree_ne_of_natDegree_ne (d ▸ by decide))
      exact h z hz (by rw [e]; rfl)
    · intro hs z hz fix
      let E := AlgHom.equalizer σ.toAlgHom (AlgHom.id K L)
      have mem : z ∈ E := fix
      rcases simple.eq_bot_or_eq_top E with bot|top
      · rw [bot] at mem
        obtain ⟨r, rfl⟩ := (show ∃ t : K, algebraMap K L t = z from mem)
        apply ir.not_isRoot_of_natDegree_ne_one (by omega) (x:=r)
        apply (algebraMap K L).injective
        change algebraMap K L (f.eval r) = algebraMap K L 0
        rwa [map_zero, ←Polynomial.eval_map_apply, mapped]
      · apply hs
        ext t
        have ht : t ∈ E := by rw [top]; trivial
        exact ht
  have total : Nat.card G=3 := (Polynomial.Gal.card_of_separable ir.separable).trans rank
  change Nat.card {σ : G // ∀ z : L, (scaledTarget L).IsRoot z → σ z ≠ z} = 2
  have eq := Nat.card_congr (Equiv.subtypeEquivProp (funext fun σ => propext (iff σ)))
  rw [eq, Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun σ : G => σ=1)]
  rw [Nat.card_eq_fintype_card] at total
  simp [total]

/-- Absolute automorphisms fixing the source field and no target root. -/
theorem rational_root_free_count :
    let K := (sourceCubic ℚ).SplittingField
    let L := (scaledTarget K).SplittingField
    Nat.card {σ : L ≃ₐ[ℚ] L //
      (∀ x : K, σ (algebraMap K L x) = algebraMap K L x) ∧
      (∀ z : L, (scaledTarget L).IsRoot z → σ z ≠ z)} = 2 := by
  let K := (sourceCubic ℚ).SplittingField
  let L := (scaledTarget K).SplittingField
  let P (σ : L → L) := ∀ z : L, (scaledTarget L).IsRoot z → σ z ≠ z
  let abs := {σ : L ≃ₐ[ℚ] L // (∀ x : K, σ (algebraMap K L x) = algebraMap K L x) ∧ P σ}
  let rel := {σ : L ≃ₐ[K] L // P σ}
  let e : abs ≃ rel :=
    { toFun := fun σ => ⟨{σ.val.toRingEquiv with commutes' := σ.property.1}, σ.property.2⟩
      invFun := fun σ => ⟨σ.val.restrictScalars ℚ, σ.val.commutes, σ.property⟩
      left_inv := fun _ => Subtype.ext (by ext; rfl)
      right_inv := fun _ => Subtype.ext (by ext; rfl) }
  exact (Nat.card_congr e).trans relative_root_free_count

private lemma eleven_ne_zero {p : ℕ} [hp : Fact p.Prime] (hne : p ≠ 11) :
    (11 : ZMod p) ≠ 0 := by
  intro h
  have dv : p ∣ 11 := (ZMod.natCast_eq_zero_iff 11 p).mp h
  exact hne ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp dv)

/-- The two finite-field root predicates are exactly the notebook's cubic divisor obstruction. -/
theorem cubic_obstruction_iff {p : ℕ} [Fact p.Prime] (h : p ≠ 11) :
    DicksonDivisors.cubicObstruction p ↔
      ((∃ x, (sourceCubic (ZMod p)).IsRoot x) ∧
        (∀ y, ¬ (scaledTarget (ZMod p)).IsRoot y)) :=
  cubic_roots_iff (eleven_ne_zero h)

#print axioms target_irreducible_over_source
#print axioms target_relative_degree
#print axioms source_degree
#print axioms joint_splitting_degree
#print axioms target_eval_scale
#print axioms cubic_roots_iff
#print axioms joint_group_order
#print axioms relative_root_free_count
#print axioms rational_root_free_count
#print axioms cubic_obstruction_iff

end Arxiv.«2211.10788».CubicFields
