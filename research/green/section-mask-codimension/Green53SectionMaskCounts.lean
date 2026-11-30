import Green53CodedSectionAlphabets
import Green53MaskOccupancyBound

/-! # Counting shortest-word coordinate systems and their section tables -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold Green53CriticalPairCodimension
namespace Green53SectionMaskCodimension
open scoped Classical
local notation "F" => ZMod 2

abbrev MaskCode (d s : ℕ) := (Fin d→Cube d)×(Cube (d-s)→Fin (s+1)→Cube s)

theorem code_card (d s : ℕ) :
    Fintype.card (MaskCode d s)=2^(d*d+s*(s+1)*2^(d-s)) := by
  simp [MaskCode,Fintype.card_prod,Fintype.card_pi,ZMod.card,pow_add,←pow_mul]
  rw [←pow_add,←pow_mul]
  congr 1

noncomputable def decode_mask {d s : ℕ} (B : (Cube s×Cube (d-s))≃ₗ[F] Cube d) (p : MaskCode d s) :=
  table_mask ((combine p.1).comp B.toLinearMap) p.2

theorem decode_size {d s : ℕ} (le : s≤d) (B : (Cube s×Cube (d-s))≃ₗ[F] Cube d)
    (p : MaskCode d s) : ((decode_mask B p).card:ℝ)/2^d≤((s:ℝ)+1)/2^s := by
  have bound := table_size ((combine p.1).comp B.toLinearMap) p.2
  have pp : (decode_mask B p).card*2^s≤(s+1)*2^d := by
    apply (Nat.mul_le_mul_right (2^s) bound).trans_eq
    rw [Nat.mul_assoc,←pow_add,Nat.sub_add_cancel le]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast pp

theorem encode_mask {d s : ℕ} (B E : (Cube s×Cube (d-s))≃ₗ[F] Cube d)
    (t : Cube (d-s)→Fin (s+1)→Cube s) :
    ∃ p : MaskCode d s,decode_mask B p=table_mask E.toLinearMap t := by
  let L := E.toLinearMap.comp B.symm.toLinearMap
  let f := read_quotient L (LinearEquiv.refl F _)
  have eqn : (combine f).comp B.toLinearMap=E.toLinearMap := by
    apply LinearMap.ext
    intro x
    change combine f (B x)=E x
    rw [show combine f=L by simpa [f] using combine_read L (LinearEquiv.refl F _)]
    simp [L]
  exact ⟨(f,t),by unfold decode_mask; rw [eqn]⟩

end Green53SectionMaskCodimension

#print axioms Green53SectionMaskCodimension.MaskCode
#print axioms Green53SectionMaskCodimension.code_card
#print axioms Green53SectionMaskCodimension.decode_mask
#print axioms Green53SectionMaskCodimension.decode_size
#print axioms Green53SectionMaskCodimension.encode_mask
