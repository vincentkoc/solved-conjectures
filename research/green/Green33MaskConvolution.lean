import Green33IntegralFourierOffsets

/-! The convolution of a flat Fourier sign spectrum with itself. -/
namespace Green33PolynomialRigidity
open Finset Green33CoreSpectrum
open scoped Classical
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- Summing a sign mask against one of its frequencies recovers that sign. -/
theorem mask_transform (σ:Freq G→ℝ) (j:Freq G) :
    ∑ x:G,j.val x*mask σ x=(Fintype.card G:ℂ)*(σ j:ℂ) := by
  have ortho (k:Freq G):(∑ x:G,j.val x*k.val (-x))=if j=k then (Fintype.card G:ℂ) else 0:=by
    change ∑ x:G,(j.val-k.val) x=_
    rw [AddChar.sum_eq_ite]
    by_cases e:j=k
    · simp [e]
    · have ne:j.val≠k.val:=fun h=>e (Subtype.ext h)
      simp [e,sub_ne_zero.mpr ne]
  unfold mask
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [←mul_assoc,←sum_mul,ortho,ite_mul,zero_mul]
  simp

/-- The nontrivial-character sum is N−1 at the origin and −1 elsewhere. -/
theorem nontrivial_sum (c:G) :
    (∑ j:Freq G,j.val (-c))=(if c=0 then (Fintype.card G:ℂ) else 0)-1 := by
  let f (χ:AddChar G ℂ):=χ (-c)
  have total:=sum_erase_add univ f (mem_univ (0:AddChar G ℂ))
  rw [sum_subtype (p:=fun χ:AddChar G ℂ=>χ≠0) (univ.erase 0) (by simp) f] at total
  have all:∑ χ:AddChar G ℂ,f χ=if c=0 then (Fintype.card G:ℂ) else 0:=by
    simp [f,AddChar.sum_apply_eq_ite]
  rw [all] at total
  change (∑ j:Freq G,j.val (-c))+1=_ at total
  linear_combination total

/-- All nonzero translates of the convolution have the exact value −|G|. -/
theorem mask_convolution (σ:Freq G→ℝ) (sign:∀ j,σ j=1 ∨ σ j= -1) (c:G) :
    ∑ x:G,mask σ x*mask σ (c-x)=(Fintype.card G:ℂ)*((if c=0 then (Fintype.card G:ℂ) else 0)-1) := by
  have expn (x:G):mask σ (c-x)=∑ j:Freq G,j.val x*(j.val (-c)*(σ j:ℂ)):=by
    unfold mask;apply sum_congr rfl
    intro j _
    rw [show -(c-x)=x+-c by abel,AddChar.map_add_eq_mul];ring
  simp_rw [expn,mul_sum]
  rw [sum_comm]
  have term (j:Freq G):∑ x:G,mask σ x*(j.val x*(j.val (-c)*(σ j:ℂ)))=(Fintype.card G:ℂ)*j.val (-c):=by
    calc
      _ = (∑ x:G,j.val x*mask σ x)*(j.val (-c)*(σ j:ℂ)):=by
        rw [sum_mul];apply sum_congr rfl;intro x _;ring
      _ = _ :=by rw [mask_transform];rcases sign j with h|h <;> rw [h] <;> push_cast <;> ring
  simp_rw [term]
  rw [←mul_sum,nontrivial_sum]

#print axioms nontrivial_sum
#print axioms mask_transform
#print axioms mask_convolution
end Green33PolynomialRigidity
