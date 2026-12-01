import Erdos722OddSetScalarStabilizers

open Finset

namespace Erdos722.OffPencil

variable {K : Type*} [Field K] [DecidableEq K] [CharP K 2]
variable (E : Subfield K) [Fintype E]

omit [CharP K 2] in
theorem scalar_product (A : Finset K) (a b c d : K) :
    scalarImage a b (scalarImage c d A) = scalarImage (a*c) (a*d+b) A := by
  unfold scalarImage
  rw [image_image]
  congr 1
  funext x
  dsimp only [Function.comp_apply]
  ring

def similar (B : Finset K) (s : Eˣ × K) := scalarImage (s.1.val : K) s.2 B

theorem similar_injective (B : Finset K) (size : B.card=Fintype.card E+1)
    (zero : (Fintype.card E : K)=0) : Function.Injective (similar E B) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ hit
  let r : E := a.val / c.val
  have c0 : (c.val : K) ≠ 0 := by exact_mod_cast c.ne_zero
  have a0 : (a.val : K) ≠ 0 := by exact_mod_cast a.ne_zero
  have r0 : (r : K) ≠ 0 := by dsimp [r];exact div_ne_zero a0 c0
  have rq : (r : K)^Fintype.card E = r := by exact_mod_cast FiniteField.pow_card r
  change scalarImage (a.val : K) b B = scalarImage (c.val : K) d B at hit
  have stable : scalarImage (r : K) ((b-d)/(c.val:K)) B=B := by
    have norm := congrArg (scalarImage (c.val : K)⁻¹ (-(c.val:K)⁻¹*d)) hit
    rw [scalar_product,scalar_product,inv_mul_cancel₀ c0] at norm
    have zz : (c.val:K)⁻¹*d+(-(c.val:K)⁻¹*d)=0 := by ring
    have aa : (c.val:K)⁻¹*(a.val:K)=(r : K) := by dsimp [r];ring
    have bb : (c.val:K)⁻¹*b+(-(c.val:K)⁻¹*d)=(b-d)/(c.val:K) := by ring
    rw [zz,aa,bb] at norm
    simpa only [scalarImage,one_mul,add_zero,image_id'] using norm
  obtain ⟨linear,shift⟩ := odd_set_stabilizer B size zero r0 rq stable
  apply Prod.ext
  · apply Units.ext
    apply Subtype.ext
    have ratio : (a.val:K)/(c.val:K)=1 := linear
    exact (div_eq_one_iff_eq c0).mp ratio
  · exact sub_eq_zero.mp (Or.resolve_right (div_eq_zero_iff.mp shift) c0)

end Erdos722.OffPencil

#print axioms Erdos722.OffPencil.similar_injective
