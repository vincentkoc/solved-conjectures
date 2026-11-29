import HosoyaOddDicksonRootAction
import HosoyaAbelianRadicalClasses
import HosoyaIndependentRadicalTranslations

/-! Odd-power descent gives independent translations. Real conjugation supplies the negative slope. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.Layer
open Polynomial QuinticTests DicksonModels DicksonDivisors PrimaryObstructions Erdos478.FrobeniusCounts HosoyaRadicalClasses
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} [NeZero n] (L : Layer K n)
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

variable [NumberField K] [IsGalois ℚ K]

omit [NumberField K] [IsGalois ℚ K] in
theorem forward_motion {g : Aut K} {m : (ZMod n)ˣ} {d : Bool → ZMod n}
    (hm : L.phase m.val=g L.z) (hd : ∀ b, g (L.lift b)=L.lift b*L.phase (d b)) :
    L.action g=⟨m,d false,d true⟩ := by
  apply L.realize_unique (L.action_spec g)
  intro b i
  cases b <;> exact L.forward_node hm (hd _) _

private def phaseUnit (i : ZMod n) : rootsOfUnity n K :=
  ⟨Units.mk0 (L.phase i) (L.phase_ne i),(mem_rootsOfUnity' ..).mpr (L.phase_pow i)⟩

/-- Both translations are attained with the quadratic and cyclotomic coordinates fixed. -/
theorem all_translations (odd : Odd n) (i j : ZMod n) :
    ∃ g : Aut K, L.action g=⟨1,i,j⟩ := by
  let : Algebra Golden K := L.incl.toRingHom.toAlgebra
  let : IsScalarTower ℚ Golden K := IsScalarTower.of_algebraMap_eq (fun x => (L.incl.commutes x).symm)
  let : FiniteDimensional Golden K := FiniteDimensional.right ℚ Golden K
  let : IsGalois Golden K := IsGalois.tower_top_of_isGalois ℚ Golden K
  let E := IntermediateField.adjoin Golden ({L.z}:Set K)
  let : IsCyclotomicExtension {n} Golden E := L.primitive.intermediateField_adjoin_isCyclotomicExtension Golden
  let : IsAbelianGalois Golden E := IsCyclotomicExtension.isAbelianGalois {n} Golden E
  let z : E := ⟨L.z,IntermediateField.subset_adjoin Golden _ (Set.mem_singleton L.z)⟩
  have field_root : IsPrimitiveRoot z n := (show IsPrimitiveRoot (E.val z) n from L.primitive).of_map_of_injective E.val.injective
  have Aeq (b : Bool) : L.lift b ^ n=algebraMap E K (algebraMap Golden E (ratio b)) := L.power b
  have ind (a b : ℕ) : (∃ y : E, y^n=(algebraMap Golden E A)^a*(algebraMap Golden E B)^b) → n∣a ∧ n∣b := by
    simpa only [map_mul,map_pow] using (abelian_relation_iff E odd a b).mp
  obtain ⟨g,hi,hj⟩ := independent_translations field_root (L.lift_ne false) (L.lift_ne true)
    (Aeq false) (Aeq true) ind (L.phaseUnit i) (L.phaseUnit j)
  let : IsScalarTower ℚ E K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let G : Aut K := g.restrictScalars ℚ
  have zfix : G L.z=L.z := g.commutes z
  refine ⟨G,L.forward_motion (d:=fun b => if b then j else i) (m:=1) ?_ ?_⟩
  · rw [zfix]
    change L.z^(1:ZMod n).val=L.z
    rw [ZMod.val_one_eq_one_mod]
    simpa only [←L.primitive.eq_orderOf,pow_one] using pow_mod_orderOf L.z 1
  · intro b
    cases b
    · exact hi.trans (mul_comm ..)
    · exact hj.trans (mul_comm ..)



/-- Complex conjugation fixes the real quadratic base and inverts every phase,
so the common slope minus one always occurs. -/
theorem negative_slope : ∃ g : Aut K, (L.action g).slope= -1 := by
  let : Algebra Golden K := L.incl.toRingHom.toAlgebra
  let : IsScalarTower ℚ Golden K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let : FiniteDimensional Golden K := FiniteDimensional.right ℚ Golden K
  let : IsGalois Golden K := IsGalois.tower_top_of_isGalois ℚ Golden K
  let : Algebra Golden ℝ := realPlace.toRingHom.toAlgebra
  let : Algebra Golden ℂ := ((algebraMap ℝ ℂ).comp realPlace.toRingHom).toAlgebra
  let : IsScalarTower Golden ℝ ℂ := IsScalarTower.of_algebraMap_eq' rfl
  let f : K →ₐ[Golden] ℂ := IsAlgClosed.lift
  let : Algebra K ℂ := f.toRingHom.toAlgebra
  let : IsScalarTower Golden K ℂ := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  let c := (Complex.conjAe.restrictScalars Golden).restrictNormal K
  let g : Aut K := c.restrictScalars ℚ
  have hf : f (g L.z)=star (f L.z) := (Complex.conjAe.restrictScalars Golden).restrictNormal_commutes K L.z
  have hnorm := ((L.primitive.map_of_injective (f:=f.toRingHom) f.injective).norm'_eq_one (NeZero.ne n))
  have hz : g L.z=L.z⁻¹ := f.injective (by change f (g L.z)=f L.z⁻¹; rw [hf,map_inv₀]; exact (Complex.inv_eq_conj hnorm).symm)
  have one : L.phase 1=L.z := by
    change L.z^(1:ZMod n).val=L.z
    rw [ZMod.val_one_eq_one_mod]
    simpa only [←L.primitive.eq_orderOf,pow_one] using pow_mod_orderOf L.z 1
  have gm : L.phase ((-1:(ZMod n)ˣ):ZMod n)=g L.z := by rw [Units.val_neg,Units.val_one,L.phase_neg,one,hz]
  have fw (b : Bool) : (g (L.lift b))^n=(L.lift b)^n := by
    rw [←map_pow,L.power]
    exact c.commutes _
  choose d hd using fun b => L.translate (L.lift_ne b) (fw b)
  exact ⟨g,congrArg Motion.slope (L.forward_motion gm hd)⟩

theorem all_slopes (a : (ZMod n)ˣ) : ∃ g : Aut K, (L.action g).slope=a := by
  have cp : a.val.val.Coprime n := (ZMod.isUnit_iff_coprime ..).mp (by simp)
  have prim := (L.primitive.pow_iff_coprime (NeZero.pos n) a.val.val).mpr cp
  have orbit : L.phase a.val ∈ MulAction.orbit (Aut K) L.z := by
    apply (Normal.minpoly_eq_iff_mem_orbit K).mp
    unfold phase
    have ident (x : K) (hx : IsPrimitiveRoot x n) : minpoly ℚ x=cyclotomic n ℚ := by
      convert! (cyclotomic_eq_minpoly_rat hx (NeZero.pos n)).symm using 2
      exact Subsingleton.elim _ _
    exact (ident _ prim).trans (ident _ L.primitive).symm
  obtain ⟨g,hg⟩ := orbit
  rcases L.slope_alternative (g:=g) (m:=a) hg.symm with h|h
  · exact ⟨g,h⟩
  · obtain ⟨c,hc⟩ := L.negative_slope
    exact ⟨c*g,by rw [map_mul,Motion.mul_slope,hc,h,neg_mul_neg,one_mul]⟩

/-- At every odd level the two actions together realize all translations
and every common unit multiplier. -/
theorem action_surjective (odd : Odd n) : Function.Surjective L.action :=
  Motion.onto L.action (L.all_translations odd) L.all_slopes

#print axioms action_surjective

end
end Arxiv.«2211.10788».OddHosoyaAction.Layer
