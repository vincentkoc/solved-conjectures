import HosoyaQuinticJointWitness
import HosoyaQuinticAffineAction

/-! A Frobenius element fixes the old root sets and inverts a fifth root of unity. -/
namespace Arxiv.«2211.10788».QuinticJointLaw
open Polynomial Erdos478 Erdos478.FrobeniusCounts QuarticTests QuinticTests
open MulAction DicksonModels PrimaryObstructions
noncomputable section
local instance : Fact (Nat.Prime 25309) := ⟨by norm_num⟩
local instance : NeZero ((5 : ℕ) : ZMod 25309) := ⟨by decide⟩

private theorem no_cyclo : primeRoots (cyclotomic 5 ℤ) 25309=0 := by
  apply Nat.card_eq_zero.mpr (Or.inl ⟨?_⟩)
  intro x
  have e := x.prop
  rw [←eval_map,map_cyclotomic] at e
  have root : IsPrimitiveRoot x.val 5 := isRoot_cyclotomic_iff.mp e
  exact (by decide : ¬5 ∣ 25309-1)
    (root.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one (root.ne_zero (by decide))))

/-- The elements fixing the real quadratic subfield send z to z or its inverse. -/
theorem orientation {K : Type*} [Field K] [NumberField K] (r : Data K) (g : Aut K)
    (fix : g (radicalFive r.z)=radicalFive r.z) : g r.z=r.z ∨ g r.z=r.z⁻¹ := by
  have nz := r.primitive.ne_zero (by decide : (5:ℕ) ≠ 0)
  apply (trace_eq (g.toRingEquiv.map_ne_zero_iff.mpr nz) nz).mp
  simp only [radicalFive,map_add,map_mul,map_one,map_ofNat] at fix
  have t : g (traceValue r.z)=traceValue (g r.z) := by simp [traceValue]
  rw [t] at fix
  linear_combination fix / 2

theorem inverse_witness {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (r : Data K)
    (sp : ∀ i : Test, (form K i).Splits) :
    ∃ h : Aut K, h r.z=r.z⁻¹ ∧ ∀ i : Test, fixed K (form ℤ i) h=size i := by
  obtain ⟨h,hh⟩ := LocalWitness.simultaneous_witness K 25309
  have old (i : Test) : fixed K (form ℤ i) h=size i := by
    apply Eq.trans _ (old_split_at_25309 i)
    apply hh _ (form_monic _ _)
    · have sep := (form_separable ℚ i (rational_regular i)).map (f:=algebraMap ℚ K)
      rwa [form_map] at sep ⊢
    · rw [form_map]; exact sp i
    · rw [form_map]; apply form_separable
      cases i <;> dsimp [regular] <;> decide +kernel
  have no : fixed K (cyclotomic 5 ℤ) h=0 := by
    apply Eq.trans _ no_cyclo
    apply hh _ (cyclotomic.monic ..)
    · rw [map_cyclotomic]; exact separable_cyclotomic _ _
    · rw [map_cyclotomic,cyclotomic_eq_prod_X_sub_primitiveRoots r.primitive]
      exact Splits.prod (fun i _ => Splits.X_sub_C _)
    · rw [map_cyclotomic]; exact separable_cyclotomic _ _
  have move : h r.z ≠ r.z := by
    intro fix
    let Y := rootType K (cyclotomic 5 ℤ)
    have root : r.z ∈ ((cyclotomic 5 ℤ).map (Int.castRingHom ℚ)).rootSet K := by
      rw [map_cyclotomic,(cyclotomic.monic 5 ℚ).mem_rootSet,←eval_map_algebraMap,map_cyclotomic]
      exact r.primitive.isRoot_cyclotomic (by decide)
    let x : Y := ⟨r.z,root⟩
    have m : x ∈ fixedBy Y h := mem_fixedBy.mpr (Subtype.ext fix)
    have pos : 0<Nat.card (fixedBy Y h) := Nat.card_pos_iff.mpr ⟨⟨⟨x,m⟩⟩,inferInstance⟩
    exact (Nat.ne_of_gt pos) no
  have realFix := all_fixed .five h (old .five) (radicalFive r.z)
    ((quadratic_root _ _).mpr (radicalFive_sq r.primitive))
  exact ⟨h,(orientation r h realFix).resolve_left move,old⟩

#print axioms orientation
#print axioms inverse_witness
end
end Arxiv.«2211.10788».QuinticJointLaw
