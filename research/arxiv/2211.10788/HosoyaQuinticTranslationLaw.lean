import HosoyaQuinticAffineAction
import Erdos478UniformQuotientLaw

/-! The two Frobenius witnesses generate the entire group of translation pairs. -/
namespace Arxiv.«2211.10788».QuinticTests
open Polynomial DicksonModels Erdos478 Erdos478.FrobeniusCounts
noncomputable section

theorem model_splits (b : Bool) : (model QuinticField 5 b).Splits := by
  cases b
  · exact family_splits 3
  · exact family_splits 4

theorem modular_witness_of_splits {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (splits : ∀ b, (model K 5 b).Splits) (p : ℕ) [Fact p.Prime] (reg : ∀ b, (model (ZMod p) 5 b).Separable) :
    ∃ g : Aut K, ∀ b, fixed K (model ℤ 5 b) g=primeRoots (model ℤ 5 b) p := by
  obtain ⟨g,hg⟩ := LocalWitness.simultaneous_witness K p
  refine ⟨g,fun b => hg _ (model_degree ℤ (by decide : 0<5) b).monic ?_ ?_ ?_⟩
  · have sep := (model_separable (by decide : 0<5) b).map (f:=algebraMap ℚ K)
    rwa [model_map] at sep ⊢
  · rw [model_map]; exact splits b
  · rw [model_map]; exact reg b

theorem modular_witness (p : ℕ) [Fact p.Prime] (reg : ∀ b, (model (ZMod p) 5 b).Separable) :
    ∃ g : Aut QuinticField, ∀ b, fixed QuinticField (model ℤ 5 b) g=primeRoots (model ℤ 5 b) p := by
  let : NumberField QuinticField := ⟨⟩
  let : IsGalois ℚ QuinticField :=
    { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal _ }
  exact modular_witness_of_splits model_splits p reg

namespace Data
variable {K : Type*} [Field K] [Algebra ℚ K] (r : Data K)
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

theorem shift_mul (g h : r.cyclo) (b : Bool) :
    r.shift (g*h) b=r.shift g b+r.shift h b := by
  apply r.phase_injective
  apply mul_left_cancel₀ (r.lift_ne b)
  have fix : g.val r.z=r.z := g.prop
  rw [←r.shift_spec]
  change g.val (h.val (r.lift b))=_
  rw [r.shift_spec h b,map_mul,r.shift_spec g b,r.phase_add,mul_assoc]
  simp only [phase,map_pow,fix]

theorem shift_one (b : Bool) : r.shift 1 b=0 := by
  have h := r.shift_mul 1 1 b
  rw [one_mul] at h
  exact add_left_cancel (a:=r.shift 1 b) ((add_zero _).trans h) |>.symm

abbrev Pair := Multiplicative (ZMod 5 × ZMod 5)

def translations : r.cyclo →* Pair where
  toFun g := Multiplicative.ofAdd (r.shift g false,r.shift g true)
  map_one' := by change (_,_)=(0,0); rw [r.shift_one,r.shift_one]
  map_mul' g h := by
    change (_,_)=(r.shift g false+r.shift h false,r.shift g true+r.shift h true)
    rw [r.shift_mul,r.shift_mul]

private theorem coordinates {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (splits : ∀ b, (model K 5 b).Splits) (s : Bool) (r : Data K) :
    ∃ h : r.cyclo, r.shift h s≠0 ∧ r.shift h (!s)=0 := by
  let : Fact (Nat.Prime 61) := ⟨by decide⟩
  let : Fact (Nat.Prime 211) := ⟨by norm_num⟩
  have counts : ∃ g : Aut K, fixed K (model ℤ 5 s) g=0 ∧
      fixed K (model ℤ 5 (!s)) g=5 := by
    cases s
    · obtain ⟨g,h⟩ := modular_witness_of_splits splits 61 regular_at_61
      exact ⟨g,(h false).trans (quintic_witness_counts false).1,
        (h true).trans (quintic_witness_counts true).1⟩
    · obtain ⟨g,h⟩ := modular_witness_of_splits splits 211 regular_at_211
      exact ⟨g,(h true).trans (quintic_witness_counts true).2,
        (h false).trans (quintic_witness_counts false).2⟩
  obtain ⟨g,zero,five⟩ := counts
  have mem : g r.z=r.z := by by_contra hn; have := r.fixed_outside g hn s; omega
  let h : r.cyclo := ⟨g,mem⟩
  exact ⟨h,fun eq => by have := (r.fixed_inside h s).mpr eq; change 0 < fixed _ _ g at this; omega,
    (r.fixed_inside h (!s)).mp (by change 0 < fixed _ _ g; omega)⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem translations_surjective_of_splits {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (splits : ∀ b, (model K 5 b).Splits) (r : Data K) : Function.Surjective r.translations := by
  obtain ⟨g,hg,gt⟩ := coordinates splits false r
  obtain ⟨h,ht,hs⟩ := coordinates splits true r
  change r.shift g true=0 at gt
  change r.shift h false=0 at hs
  intro q
  let u := q.toAdd.1/r.shift g false
  let v := q.toAdd.2/r.shift h true
  refine ⟨g^u.val*h^v.val,?_⟩
  rw [map_mul,map_pow,map_pow]
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul,toAdd_pow]
  apply Prod.ext
  · change u.val • r.shift g false + v.val • r.shift h false = _
    rw [hs,nsmul_zero,add_zero,nsmul_eq_mul,ZMod.natCast_zmod_val]
    exact div_mul_cancel₀ _ hg
  · change u.val • r.shift g true + v.val • r.shift h true = _
    rw [gt,nsmul_zero,zero_add,nsmul_eq_mul,ZMod.natCast_zmod_val]
    exact div_mul_cancel₀ _ ht

theorem translations_surjective (r : Data QuinticField) : Function.Surjective r.translations := by
  let : NumberField QuinticField := ⟨⟩
  let : IsGalois ℚ QuinticField :=
    { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal _ }
  exact translations_surjective_of_splits model_splits r

#print axioms modular_witness_of_splits
#print axioms translations_surjective_of_splits
#print axioms modular_witness
#print axioms translations_surjective
end Data
end
end Arxiv.«2211.10788».QuinticTests
