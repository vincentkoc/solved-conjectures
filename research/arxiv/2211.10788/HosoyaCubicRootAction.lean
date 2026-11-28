import HosoyaCubicSplittingFields
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.Tactic

/-! Automorphisms of two split cubics with the same discriminant square class. -/
namespace Arxiv.«2211.10788».CubicDensity
open Polynomial

private structure Triple {L : Type*} [Field L] (P : L[X]) where
  x : L
  y : L
  z : L
  roots : ∀ t, P.IsRoot t ↔ t=x ∨ t=y ∨ t=z

private def Triple.delta {L : Type*} [Field L] {P : L[X]} (t : Triple P) : L :=
  (t.x-t.y)*(t.x-t.z)*(t.y-t.z)

private theorem Triple.delta_fixed_of_no_root {L : Type*} [Field L] [Algebra ℚ L] {P : L[X]}
    (t : Triple P) (g : L ≃ₐ[ℚ] L) (perm : ∀ r, P.IsRoot r → P.IsRoot (g r))
    (free : ∀ r, P.IsRoot r → g r ≠ r) (nz : t.delta ≠ 0) : g t.delta=t.delta := by
  have hx := (t.roots _).mpr (Or.inl rfl : t.x=t.x ∨ _)
  have hy : P.IsRoot t.y := (t.roots _).mpr (Or.inr (Or.inl rfl))
  have hz : P.IsRoot t.z := (t.roots _).mpr (Or.inr (Or.inr rfl))
  have px := (t.roots _).mp (perm _ hx)
  have py := (t.roots _).mp (perm _ hy)
  have pz := (t.roots _).mp (perm _ hz)
  have fx := free _ hx
  have fy := free _ hy
  have fz := free _ hz
  have xy : t.x ≠ t.y := by intro h; exact nz (by simp [Triple.delta,h])
  have yz : t.y ≠ t.z := by intro h; exact nz (by simp [Triple.delta,h])
  have xz : t.x ≠ t.z := by intro h; exact nz (by simp [Triple.delta,h])
  have exy := g.injective.ne xy
  have eyz := g.injective.ne yz
  have exz := g.injective.ne xz
  have cycles : (g t.x=t.y ∧ g t.y=t.z ∧ g t.z=t.x) ∨
      (g t.x=t.z ∧ g t.y=t.x ∧ g t.z=t.y) := by grind
  rcases cycles with ⟨a,b,c⟩|⟨a,b,c⟩ <;> simp only [Triple.delta,map_mul,map_sub,a,b,c] <;> ring

private theorem Triple.fixes_all {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] {P : L[X]}
    (t : Triple P) (g : L ≃ₐ[ℚ] L) (perm : ∀ r, P.IsRoot r → P.IsRoot (g r))
    (one : ∃ r, P.IsRoot r ∧ g r = r) (nz : t.delta ≠ 0) (fix : g t.delta=t.delta) :
    ∀ r, P.IsRoot r → g r=r := by
  have hx : P.IsRoot t.x := (t.roots _).mpr (Or.inl rfl)
  have hy : P.IsRoot t.y := (t.roots _).mpr (Or.inr (Or.inl rfl))
  have hz : P.IsRoot t.z := (t.roots _).mpr (Or.inr (Or.inr rfl))
  have px := (t.roots _).mp (perm _ hx)
  have py := (t.roots _).mp (perm _ hy)
  have pz := (t.roots _).mp (perm _ hz)
  have xy : t.x ≠ t.y := by intro h; exact nz (by simp [Triple.delta,h])
  have yz : t.y ≠ t.z := by intro h; exact nz (by simp [Triple.delta,h])
  have xz : t.x ≠ t.z := by intro h; exact nz (by simp [Triple.delta,h])
  have exy := g.injective.ne xy
  have eyz := g.injective.ne yz
  have exz := g.injective.ne xz
  obtain ⟨a,ha,fa⟩ := one
  have pa := (t.roots _).mp ha
  have perms : (g t.x=t.x ∧ g t.y=t.y ∧ g t.z=t.z) ∨
      (g t.x=t.x ∧ g t.y=t.z ∧ g t.z=t.y) ∨
      (g t.x=t.y ∧ g t.y=t.x ∧ g t.z=t.z) ∨
      (g t.x=t.z ∧ g t.y=t.y ∧ g t.z=t.x) := by grind
  rcases perms with h|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · intro r hr
    have := (t.roots _).mp hr
    grind
  all_goals
    exfalso
    apply nz
    have flip : g t.delta = -t.delta := by simp only [Triple.delta,map_mul,map_sub,a,b,c]; ring
    rw [fix] at flip
    linear_combination flip/2

private noncomputable def depressed {L : Type*} [Field L] (a b : L) : L[X] :=
  X^3+C a*X+C b

private theorem exists_triple {L : Type*} [Field L] (a b : L)
    (spl : (depressed a b).Splits) :
    ∃ t : Triple (depressed a b), t.delta^2 = -4*a^3-27*b^2 := by
  let f : Cubic L := ⟨1,0,a,b⟩
  have hf : f.a ≠ 0 := one_ne_zero
  have eq : f.toPoly = depressed a b := by simp [f,Cubic.toPoly,depressed]
  have hs : (f.toPoly.map (RingHom.id L)).Splits := by simpa [eq] using spl
  obtain ⟨x,y,z,hr⟩ := (Cubic.splits_iff_roots_eq_three (φ:=RingHom.id L) hf).mp hs
  have split := Cubic.eq_prod_three_roots (φ:=RingHom.id L) hf hr
  have hf' : depressed a b = (X-C x)*(X-C y)*(X-C z) := by simpa [f,Cubic.map_toPoly,←eq] using split
  have roots (r : L) : (depressed a b).IsRoot r ↔ r=x ∨ r=y ∨ r=z := by
    rw [hf']
    simp [IsRoot.def,sub_eq_zero,or_assoc]
  refine ⟨⟨x,y,z,roots⟩,?_⟩
  have disc := Cubic.discr_eq_prod_three_roots (φ:=RingHom.id L) hf hr
  simpa [f,Cubic.discr,Triple.delta] using disc.symm

/-- The target's root-free automorphisms that fix one source root fix all of them. -/
private theorem shared_discriminant {L : Type*} [Field L] [CharZero L] [Algebra ℚ L]
    (sa : (depressed (-3:L) 3).Splits) (sb : (depressed (-363:L) (-3267)).Splits)
    (g : L ≃ₐ[ℚ] L) (ha : ∃ r, (depressed (-3:L) 3).IsRoot r ∧ g r=r)
    (hb : ∀ r, (depressed (-363:L) (-3267)).IsRoot r → g r ≠ r) :
    ∀ r, (depressed (-3:L) 3).IsRoot r → g r=r := by
  obtain ⟨a,da⟩ := exists_triple (-3:L) 3 sa
  obtain ⟨b,db⟩ := exists_triple (-363:L) (-3267) sb
  have an : a.delta ≠ 0 := by intro h; rw [h] at da; norm_num at da
  have bn : b.delta ≠ 0 := by intro h; rw [h] at db; norm_num at db
  have stable (u v : ℤ) (x : L) (hx : (depressed (u:L) v).IsRoot x) :
      (depressed (u:L) v).IsRoot (g x) := by
    simp only [depressed,IsRoot.def,eval_add,eval_pow,eval_C,eval_X,eval_mul] at hx ⊢
    simpa only [map_add,map_pow,map_mul,map_intCast,map_zero] using congrArg g hx
  have sb' : g b.delta=b.delta := b.delta_fixed_of_no_root g
    (by simpa using stable (-363) (-3267)) hb bn
  have scale : b.delta^2=(847*a.delta)^2 := by linear_combination db-847^2*da
  have fix : g a.delta=a.delta := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp scale with h|h
    · rw [h,map_mul,map_ofNat] at sb'
      exact (mul_left_cancel₀ (by norm_num : (847:L) ≠ 0)) sb'
    · rw [h,map_neg,map_mul,map_ofNat] at sb'
      exact (mul_left_cancel₀ (by norm_num : (847:L) ≠ 0)) (neg_injective sb')
  exact a.fixes_all g (by simpa using stable (-3) 3) ha an fix

private theorem field_stabilizer {F K L : Type*} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L] (P : F[X])
    [P.IsSplittingField F K] (g : L ≃ₐ[F] L) :
    (∀ x : K, g (algebraMap K L x) = algebraMap K L x) ↔
      ∀ r ∈ P.rootSet L, g r = r := by
  let i := IsScalarTower.toAlgHom F K L
  have image := (IsSplittingField.splits K P).image_rootSet i
  constructor
  · intro h r hr
    rw [←image] at hr
    obtain ⟨x,_,rfl⟩ := hr
    exact h x
  · intro h x
    have eq : g.toAlgHom.comp i = i := by
      apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet K P)
      intro y hy
      apply h
      rw [←image]
      exact ⟨y,hy,rfl⟩
    exact DFunLike.congr_fun eq x

private theorem separable_depressed (a b : ℚ) (hd : 4*a^3+27*b^2≠0) :
    (depressed a b).Separable := by
  let d := 4*a^3+27*b^2
  let w : ℚ[X] := -6*C a*X+9*C b
  rw [separable_def']
  refine ⟨C d⁻¹ * (3*w), C d⁻¹ * (4*(C a)^2-X*w), ?_⟩
  have factor : 3*w*(depressed a b) + (4*(C a)^2-X*w)*(depressed a b).derivative = C d := by
    simp [depressed,w,d,derivative_mul,map_ofNat]
    ring
  calc _ = C d⁻¹ * (3*w*(depressed a b) + (4*(C a)^2-X*w)*(depressed a b).derivative) := by ring
       _ = 1 := by rw [factor,←map_mul,inv_mul_cancel₀ hd,map_one]


open CubicFields
/-- Rational splitting field of the source cubic. -/
abbrev SourceField := (sourceCubic ℚ).SplittingField
/-- Product splitting field presented as the target extension of the source field. -/
abbrev JointField := (scaledTarget SourceField).SplittingField

private lemma source_mapped (R : Type*) [Field R] [Algebra ℚ R] :
    (sourceCubic ℚ).map (algebraMap ℚ R) = sourceCubic R := by
  simp [sourceCubic,Polynomial.map_ofNat]

/-- This tower is a splitting field for the product of both cubics. -/
theorem tower_splitting : IsSplittingField ℚ JointField (sourceCubic ℚ * scaledTarget ℚ) := by
  let K := SourceField
  let L := JointField
  let : Algebra ℚ K := Polynomial.SplittingField.instAlgebra (sourceCubic ℚ)
  let : IsSplittingField ℚ K (sourceCubic ℚ) := IsSplittingField.splittingField (sourceCubic ℚ)
  have bm : (scaledTarget ℚ).map (algebraMap ℚ K)=scaledTarget K := by simp [scaledTarget,Polynomial.map_ofNat]
  let : IsSplittingField K L ((scaledTarget ℚ).map (algebraMap ℚ K)) := by
    rw [bm]; exact IsSplittingField.splittingField _
  have a0 : sourceCubic ℚ ≠ 0 := by
    have d : (sourceCubic ℚ).natDegree=3 := by unfold sourceCubic;compute_degree!
    intro e;simp [e] at d
  have b0 : scaledTarget ℚ ≠ 0 := by
    have d : (scaledTarget ℚ).natDegree=3 := by unfold scaledTarget; compute_degree!
    intro e;simp [e] at d
  exact IsSplittingField.mul (K:=K) L _ _ a0 b0

private lemma map_source {R S : Type*} [Field R] [Field S] (f : R →+* S) :
    (sourceCubic R).map f = sourceCubic S := by simp [sourceCubic,Polynomial.map_ofNat]

private lemma map_target {R S : Type*} [Field R] [Field S] (f : R →+* S) :
    (scaledTarget R).map f = scaledTarget S := by simp [scaledTarget,Polynomial.map_ofNat]

private lemma source_deg (R : Type*) [Field R] : (sourceCubic R).natDegree=3 := by
  unfold sourceCubic
  compute_degree!

theorem source_split : (sourceCubic JointField).Splits := by
  have s := Polynomial.SplittingField.splits (sourceCubic ℚ)
  rw [source_mapped] at s
  have h := s.map (algebraMap SourceField JointField)
  rwa [map_source] at h

theorem target_split : (scaledTarget JointField).Splits := by
  have h := Polynomial.SplittingField.splits (scaledTarget SourceField)
  rwa [map_target] at h

theorem source_root (x : JointField) :
    x ∈ (sourceCubic ℚ).rootSet JointField ↔ (sourceCubic JointField).IsRoot x := by
  have mon : (sourceCubic ℚ).Monic := by unfold sourceCubic;monicity!
  rw [mon.mem_rootSet]
  simp [sourceCubic,IsRoot.def,eval_ofNat,map_ofNat]

/-- A root on the source and none on the target is exactly the two-element
condition already counted in the joint field. -/
private theorem group_obstruction (g : JointField ≃ₐ[ℚ] JointField) :
    ((∃ r, (sourceCubic JointField).IsRoot r ∧ g r=r) ∧
      (∀ r, (scaledTarget JointField).IsRoot r → g r≠r)) ↔
    ((∀ x : SourceField, g (algebraMap SourceField JointField x)=algebraMap SourceField JointField x) ∧
      (∀ r, (scaledTarget JointField).IsRoot r → g r≠r)) := by
  let : Algebra ℚ SourceField := Polynomial.SplittingField.instAlgebra (sourceCubic ℚ)
  let : IsSplittingField ℚ SourceField (sourceCubic ℚ) := IsSplittingField.splittingField _
  have fixed := field_stabilizer (K:=SourceField) (sourceCubic ℚ) g
  have ea : depressed (-3:JointField) 3 = sourceCubic JointField := by simp only [depressed,sourceCubic,map_neg,map_ofNat]; ring
  have eb : depressed (-363:JointField) (-3267) = scaledTarget JointField := by simp only [depressed,scaledTarget,map_neg,map_ofNat]; ring
  have common := shared_discriminant (L:=JointField)
  rw [ea,eb] at common
  constructor
  · rintro ⟨one,no⟩
    refine ⟨fixed.mpr ?_,no⟩
    exact fun r hr => common source_split target_split g one no r ((source_root r).mp hr)
  · rintro ⟨base,no⟩
    have d : (sourceCubic JointField).natDegree = 3 := source_deg JointField
    obtain ⟨x,hx⟩ := source_split.exists_eval_eq_zero (degree_ne_of_natDegree_ne (d ▸ by decide))
    exact ⟨⟨x,hx,fixed.mp base x ((source_root x).mpr hx)⟩,no⟩

/-- Exactly two automorphisms fix some source root and no target root. -/
theorem fixed_event_card :
    Nat.card {g : JointField ≃ₐ[ℚ] JointField //
      (∃ r, (sourceCubic JointField).IsRoot r ∧ g r=r) ∧
        (∀ r, (scaledTarget JointField).IsRoot r → g r ≠ r)} = 2 := by
  exact (Nat.card_congr (Equiv.subtypeEquivProp (funext fun g => propext (group_obstruction g)))).trans rational_root_free_count

/-- Order of the rational automorphism group of the concrete splitting tower. -/
theorem field_group_card : Nat.card (JointField ≃ₐ[ℚ] JointField) = 18 := by
  let : IsSplittingField ℚ JointField (sourceCubic ℚ * scaledTarget ℚ) := tower_splitting
  let : Module.Finite ℚ JointField := IsSplittingField.finiteDimensional JointField (sourceCubic ℚ * scaledTarget ℚ)
  let : IsGalois ℚ JointField :=
    { to_isSeparable := inferInstance, to_normal := Normal.of_isSplittingField (sourceCubic ℚ * scaledTarget ℚ) }
  rw [IsGalois.card_aut_eq_finrank]
  exact (IsSplittingField.algEquiv JointField (sourceCubic ℚ*scaledTarget ℚ)).toLinearEquiv.finrank_eq.trans joint_splitting_degree


/-- Both integral cubics defining the obstruction are separable over the rationals. -/
theorem rational_separable : (sourceCubic ℚ).Separable ∧ (scaledTarget ℚ).Separable := by
  have a : depressed (-3:ℚ) 3 = sourceCubic ℚ := by simp only [depressed,sourceCubic,map_neg,map_ofNat];ring
  have b : depressed (-363:ℚ) (-3267) = scaledTarget ℚ := by simp only [depressed,scaledTarget,map_neg,map_ofNat];ring
  exact ⟨a ▸ separable_depressed (-3) 3 (by norm_num),b ▸ separable_depressed (-363) (-3267) (by norm_num)⟩

#print axioms tower_splitting
#print axioms source_split
#print axioms target_split
#print axioms source_root
#print axioms fixed_event_card
#print axioms field_group_card
#print axioms rational_separable

end Arxiv.«2211.10788».CubicDensity
