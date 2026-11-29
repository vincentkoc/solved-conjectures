import Green33IntegralMaskDoubling
import Green33IntegralMaskMoments

/-! Exact correction and residue in the rational Fourier case. -/
namespace Green33PolynomialRigidity
open Finset Green33CoreSpectrum
open scoped Classical
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem rational_offset (S:Finset (Freq G)) (odd:Odd (Fintype.card G)) (half:∀ z:G,∃ u,u+u=z)
    (y:G→ℤ) (integer:∀ x,mask (pattern S) x=(y x:ℂ)) (a:G) :
    2*mask (offset half S) a=1-(if a=0 then (Fintype.card G:ℂ) else 0) := by
  have dbl:=doubling_sign S odd half y integer
  have ofst (j:Freq G):offset half S j= -1/2:=by
    unfold offset;rw [dbl j];simp [pattern];split_ifs <;> norm_num
  unfold mask
  simp_rw [ofst]
  rw [←sum_mul,nontrivial_sum];push_cast;ring

/-- Once the scaled nonconstant term is a unit modulo the quotient
order, a single sign works simultaneously at every divisor. -/
theorem exact_mask_sign (S:Finset (Freq G)) (large:1<Fintype.card G)
    (y:G→ℤ) (integer:∀ x,mask (pattern S) x=(y x:ℂ))
    (h k:ZMod (Fintype.card G)) (unit:IsUnit h)
    (data:∀ x,h*(y x:ZMod (Fintype.card G))+1= -2*k) :
    2*k+1=h ∨ 2*k+1= -h := by
  have sign (j:Freq G):pattern S j=1 ∨ pattern S j= -1:=by simp only [pattern];split_ifs <;> simp
  have obs (x:G):h*(y x:ZMod (Fintype.card G))= -(2*k+1):=by linear_combination data x
  rcases common_mask_sign _ sign large y integer h _ unit obs with pos|neg
  · right;linear_combination -pos
  · left;linear_combination -neg

#print axioms rational_offset
#print axioms exact_mask_sign
end Green33PolynomialRigidity
