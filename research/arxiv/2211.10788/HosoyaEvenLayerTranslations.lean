import HosoyaOddFullAffineImage
import HosoyaGoldenPhaseEmbedding

/-! Independent even translations in both labelled Dickson root sets. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.Layer
open Polynomial QuinticTests DicksonModels DicksonDivisors PrimaryObstructions Erdos478.FrobeniusCounts
open HosoyaRadicalClasses HosoyaEvenRadicals HosoyaRadicalDegrees
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] {m : ℕ} [NeZero (2*m)] (L : Layer K (2*m))
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

private def twicePhaseUnit (i : ZMod (2*m)) : rootsOfUnity m K := by
  refine ⟨Units.mk0 (L.phase (2*i)) (L.phase_ne _),(mem_rootsOfUnity' ..).mpr ?_⟩
  change L.phase (2*i)^m=1
  rw [two_mul i,L.phase_add,←pow_two,←pow_mul]
  exact L.phase_pow i

variable [NumberField K] [IsGalois ℚ K]

theorem even_translations (hm : 0 < m) (dv : 44∣2*m) (i j : ZMod (2*m)) :
    ∃ g : Aut K, L.action g=⟨1,2*i,2*j⟩ := by
  let n := 2*m
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨by dsimp [n]; omega⟩
  let : NeZero (n:Golden) := ⟨by exact_mod_cast NeZero.ne n⟩
  let : NeZero (5*n) := ⟨by dsimp [n]; omega⟩
  let : Algebra Golden K := L.incl.toRingHom.toAlgebra
  let : IsScalarTower ℚ Golden K := IsScalarTower.of_algebraMap_eq (fun x => (L.incl.commutes x).symm)
  let : FiniteDimensional Golden K := FiniteDimensional.right ℚ Golden K
  let : IsGalois Golden K := IsGalois.tower_top_of_isGalois ℚ Golden K
  let E := IntermediateField.adjoin Golden ({L.z}:Set K)
  let : IsScalarTower ℚ Golden E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let C := CyclotomicField n Golden
  let D := CyclotomicField (5*n) ℚ
  let : IsCyclotomicExtension {n} Golden E := L.primitive.intermediateField_adjoin_isCyclotomicExtension Golden
  let : IsCyclotomicExtension {n} Golden C := CyclotomicField.isCyclotomicExtension n Golden
  let : IsCyclotomicExtension {5*n} ℚ D := CyclotomicField.isCyclotomicExtension (5*n) ℚ
  let : FiniteDimensional ℚ E := Module.Finite.trans Golden E
  let : IsAbelianGalois ℚ D := IsCyclotomicExtension.isAbelianGalois {5*n} ℚ D
  obtain ⟨emb⟩ := phase_embedding (n:=n) (NeZero.pos n)
  let equiv := IsCyclotomicExtension.algEquiv {n} Golden E C
  let : IsAbelianGalois ℚ E := IsAbelianGalois.of_algHom (emb.comp equiv.toRingHom.toRatAlgHom)
  let z : E := ⟨L.z,IntermediateField.subset_adjoin Golden _ (Set.mem_singleton L.z)⟩
  have pz : IsPrimitiveRoot z (2*m) :=
    (show IsPrimitiveRoot (E.val z) (2*m) from L.primitive).of_map_of_injective E.val.injective
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := radical_squares (E:=E) (by omega : 0<2*m) dv pz
  let f := algebraMap E K
  have choose {t : K} {c a : E} (ht : t^(2*m)=f a) (hc : c^2=a) :
      ∃ d : E,d^2=a ∧ t^m=f d := by
    have eq : (t^m)^2=(f c)^2 := by rw [←pow_mul,mul_comm m 2,ht,←map_pow,hc]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with l|r
    · exact ⟨c,hc,l⟩
    · exact ⟨-c,by simpa using hc,by simpa using r⟩
  have hA : L.lift false ^ (2*m)=f (algebraMap Golden E A) := L.power false
  have hB : L.lift true ^ (2*m)=f (algebraMap Golden E B) := L.power true
  obtain ⟨c,hc,rc⟩ := choose hA hu
  obtain ⟨d,hd,sd⟩ := choose hB hv
  have ind (i j : ℕ) (h : ∃ y : E,y^m=c^i*d^j) : m∣i ∧ m∣j := by
    obtain ⟨y,hy⟩ := h
    apply half_exponents (E:=E) hm i j
    refine ⟨y,?_⟩
    rw [map_mul,map_pow,map_pow,mul_comm 2 m,pow_mul,hy,mul_pow,←pow_mul,←pow_mul,
      mul_comm i 2,mul_comm j 2,pow_mul c,pow_mul d,hc,hd]
  obtain ⟨ξ,pξ⟩ := primitive_at_divisor (by omega : 0<2*m) (dvd_mul_left m 2) pz
  obtain ⟨g,hi,hj⟩ := independent_translations pξ (L.lift_ne false) (L.lift_ne true)
    rc sd ind (L.twicePhaseUnit i) (L.twicePhaseUnit j)
  let : IsScalarTower ℚ E K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let G : Aut K := g.restrictScalars ℚ
  have zfix : G L.z=L.z := g.commutes z
  refine ⟨G,L.forward_motion (d:=fun b => if b then 2*j else 2*i) (m:=1) ?_ ?_⟩
  · rw [zfix]
    change L.z^(1:ZMod (2*m)).val=L.z
    rw [ZMod.val_one_eq_one_mod]
    simpa only [←L.primitive.eq_orderOf,pow_one] using pow_mod_orderOf L.z 1
  · intro b
    cases b
    · exact hi.trans (mul_comm ..)
    · exact hj.trans (mul_comm ..)

#print axioms even_translations
end
end Arxiv.«2211.10788».OddHosoyaAction.Layer
