import Green33MaskConvolution
import Green33CommonMaskResidue

/-! The first two moments of integral Fourier masks and their common residue. -/
namespace Green33PolynomialRigidity
open Finset Green33CoreSpectrum
open scoped Classical ComplexConjugate
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
private theorem mask_neg (σ:Freq G→ℝ) (a:G) : mask σ (-a)=conj (mask σ a):=by
  simp only [mask,neg_neg,map_sum,map_mul,Complex.conj_ofReal]
  apply sum_congr rfl;intro j _
  rw [←Complex.inv_eq_conj (AddChar.norm_apply ..),AddChar.map_neg_eq_inv,inv_inv]

theorem integral_mask_moments (σ:Freq G→ℝ) (sign:∀ j,σ j=1 ∨ σ j= -1)
    (y:G→ℤ) (eq:∀ x,mask σ x=(y x:ℂ)) :
    (∑ x:G,y x)=0 ∧ (∑ x:G,(y x)^2)=(Fintype.card G:ℤ)*(Fintype.card G-1) := by
  have zero:(∑ x:G,mask σ x)=0:=by
    unfold mask;rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [←sum_mul]
    have part:(∑ x:G,j.val (-x))=0:=by
      change ∑ x:G,(-j.val) x=0
      rw [AddChar.sum_eq_ite,if_neg (neg_ne_zero.mpr j.property)]
    rw [part,zero_mul]
  have sq:=mask_convolution σ sign 0
  have neg (x:G):mask σ (0-x)=(y x:ℂ):=by rw [zero_sub,mask_neg,eq];simp
  simp_rw [neg,eq,←pow_two] at sq
  simp only [ite_true] at sq
  simp_rw [eq] at zero
  exact ⟨by exact_mod_cast zero,by exact_mod_cast sq⟩

/-- One unit multiplier of an integral sign mask cannot take unrelated
square-root signs in the prime factors of the quotient order. -/
theorem common_mask_sign (σ:Freq G→ℝ) (sign:∀ j,σ j=1 ∨ σ j= -1) (large:1<Fintype.card G)
    (y:G→ℤ) (eq:∀ x,mask σ x=(y x:ℂ)) (h c:ZMod (Fintype.card G)) (unit:IsUnit h)
    (same:∀ x,h*(y x:ZMod (Fintype.card G))=c) : c=h ∨ c= -h := by
  let N:=Fintype.card G
  let : NeZero N:=⟨Nat.ne_of_gt (by omega : 0<Fintype.card G)⟩
  let t:ℤ:=((y 0:ZMod N).val:ℤ)
  have uniform (x:G):((y x:ℤ):ZMod N)=(t:ZMod N):=by
    have z:=unit.mul_left_cancel ((same x).trans (same 0).symm)
    simpa only [t,Int.cast_natCast,ZMod.natCast_zmod_val] using z
  obtain ⟨mean,sq⟩:=integral_mask_moments σ sign y eq
  have dv (x:G):(N:ℤ)∣y x-t:=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    rw [Int.cast_sub,uniform,sub_self]
  obtain first|last:=common_residue y large mean sq t (Int.natCast_nonneg _) (by dsimp only [t];change ((y 0:ZMod N).val:ℤ)<(N:ℤ);exact_mod_cast ZMod.val_lt (y 0:ZMod N)) dv
  · left;rw [←same 0,uniform,first];simp
  · right
    have val:(t:ZMod N)= -1:=by
      rw [last,Int.cast_sub,Int.cast_natCast,Int.cast_one]
      change (N:ZMod N)-1= -1
      simp
    rw [←same 0,uniform,val];ring

#print axioms integral_mask_moments
#print axioms common_mask_sign
end Green33PolynomialRigidity
