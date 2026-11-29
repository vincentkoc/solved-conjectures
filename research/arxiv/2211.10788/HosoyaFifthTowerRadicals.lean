import HosoyaFifthTowerTranslations

/-! The two radicals defining the Hosoya tests have full joint Kummer image
at every fifth-power level, already on the derived Galois group. -/
namespace Arxiv.«2211.10788».FifthTower
open Polynomial QuinticTests Erdos478.FrobeniusCounts
noncomputable section
structure Layer (K : Type*) [Field K] (e : ℕ) where
  z : K
  primitive : IsPrimitiveRoot z (modulus e)
  lift : Bool → K
  power : ∀ b, lift b ^ modulus e=torusValue (radicalFive (z^(5^e))) b

namespace Layer
variable {K : Type*} [Field K] {e : ℕ} (L : Layer K e)

def first : Data K where
  z := L.z^(5^e)
  primitive := L.primitive.pow (by positivity) (pow_succ 5 e)
  lift b := L.lift b^(5^e)
  fifth b := by rw [←pow_mul,←pow_succ,L.power]

def phase (i : Residue e) := L.z^i.val

theorem phase_injective : Function.Injective L.phase := fun i j h =>
  ZMod.val_injective _ (L.primitive.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h)

theorem phase_add (i j : Residue e) : L.phase (i+j)=L.phase i*L.phase j := by
  simp only [phase,ZMod.val_add,←pow_add]
  simpa only [←L.primitive.eq_orderOf] using pow_mod_orderOf L.z (i.val+j.val)

theorem phase_reduction (i : Residue e) : L.phase i ^ (5^e)=L.first.phase (reduce e i) := by
  have red : reduce e i=(i.val:ZMod 5) := by
    conv_lhs => rw [←ZMod.natCast_zmod_val i,map_natCast]
  rw [red,Data.phase,ZMod.val_natCast,phase,←pow_mul,Nat.mul_comm,pow_mul]
  change L.first.z^i.val=L.first.z^(i.val%5)
  simpa only [←L.first.primitive.eq_orderOf] using (pow_mod_orderOf L.first.z i.val).symm

variable [NumberField K]
private theorem lift_ne (b : Bool) : L.lift b≠0 := by
  intro h
  exact L.first.lift_ne b (by change L.lift b^(5^e)=0; rw [h,zero_pow (by positivity : 5^e≠0)])

def cyclo := MulAction.stabilizer (Aut K) L.z

def fromDerived : commutator (Aut K) →* L.cyclo :=
  Subgroup.inclusion (fun g hg => derived_fixes_root L.primitive ⟨g,hg⟩)

private theorem translate (g : L.cyclo) (b : Bool) :
    ∃ i : Residue e, g.val (L.lift b)=L.lift b*L.phase i := by
  have fix : g.val L.z=L.z := g.prop
  have fix₅ : g.val L.first.z=L.first.z := by change g.val (L.z^(5^e))=_; rw [map_pow,fix]; rfl
  have base := L.first.orientation_preserved b g.val (Or.inl fix₅)
  have eq : g.val (L.lift b)^modulus e=L.lift b^modulus e := by
    change (g.val (L.lift b^(5^e)))^5=(L.lift b^(5^e))^5 at base
    simpa only [map_pow,←pow_mul,←pow_succ] using base
  obtain ⟨i,hi,hv⟩ := L.primitive.eq_pow_of_pow_eq_one
    (ξ:=g.val (L.lift b)/L.lift b) (by rw [div_pow,eq,div_self (pow_ne_zero _ (L.lift_ne b))])
  refine ⟨(i : Residue e),?_⟩
  rw [phase,ZMod.val_natCast_of_lt hi,hv]
  field_simp [L.lift_ne b]

def shift (g : L.cyclo) (b : Bool) : Residue e := (L.translate g b).choose

theorem shift_spec (g : L.cyclo) (b : Bool) :
    g.val (L.lift b)=L.lift b*L.phase (L.shift g b) := (L.translate g b).choose_spec

private theorem shift_mul (g h : L.cyclo) (b : Bool) :
    L.shift (g*h) b=L.shift g b+L.shift h b := by
  apply L.phase_injective
  apply mul_left_cancel₀ (L.lift_ne b)
  rw [←L.shift_spec]
  change g.val (h.val (L.lift b))=_
  rw [L.shift_spec h,map_mul,L.shift_spec g,L.phase_add,mul_assoc]
  simp only [phase,map_pow,show g.val L.z=L.z from g.prop]

def translations : L.cyclo →* Vector e where
  toFun g := Multiplicative.ofAdd (L.shift g false,L.shift g true)
  map_one' := by
    have one (b : Bool) : L.shift 1 b=0 := by
      have h := L.shift_mul 1 1 b
      rw [one_mul] at h
      exact add_left_cancel (a:=L.shift 1 b) ((add_zero _).trans h) |>.symm
    change (_,_)=(0,0)
    rw [one,one]
  map_mul' g h := by
    change (_,_)=(L.shift g false+L.shift h false,L.shift g true+L.shift h true)
    rw [L.shift_mul,L.shift_mul]

variable [IsGalois ℚ K]

/-- In any common normal field containing the radicals and the quintic trace
roots, all pairs of shifts at level 5^(e+1) occur on the derived subgroup. -/
theorem derived_translations_surjective (sp : ∀ b, (DicksonModels.model K 5 b).Splits) :
    Function.Surjective (L.translations.comp L.fromDerived) := by
  apply lift_translation_basis
  intro x y
  obtain ⟨g,hx,hy⟩ := fifth_shifts_in_derived L.first sp x y
  have low (b : Bool) : g.val (L.first.lift b)=
      L.first.lift b*L.first.phase (reduce e (L.shift (L.fromDerived g) b)) := by
    change (L.fromDerived g).val (L.lift b^(5^e))=L.lift b^(5^e)*_
    rw [map_pow,L.shift_spec,mul_pow,L.phase_reduction]
  refine ⟨g,?_,?_⟩
  · exact L.first.phase_injective (mul_left_cancel₀ (L.first.lift_ne false) ((low false).symm.trans hx))
  · exact L.first.phase_injective (mul_left_cancel₀ (L.first.lift_ne true) ((low true).symm.trans hy))

theorem translations_surjective (sp : ∀ b, (DicksonModels.model K 5 b).Splits) :
    Function.Surjective L.translations := fun w => by
  obtain ⟨g,hg⟩ := L.derived_translations_surjective sp w
  exact ⟨L.fromDerived g,hg⟩

#print axioms derived_translations_surjective
#print axioms translations_surjective
end Layer
end
end Arxiv.«2211.10788».FifthTower
