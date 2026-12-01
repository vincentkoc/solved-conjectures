import Green51OddCriticalCoverage
import Green51EvenCubicRareCoverLaw

/-! # the odd-degree upper bound for the physical exponent two -/

open scoped Pointwise

open Finset Green51FibreBalance Green51EvenRelationCovers Green51PowerOrbitOptima
open scoped Classical

namespace Green51CriticalCubicParity

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem exponent_two_orbit {m : ℕ} (card : Fintype.card K=2^m) (s : K) :
    s ≠ 0 ↔ s ∈ orbit K (2^(2+m)-3) := by
  constructor
  · intro ns
    refine mem_image.mpr ⟨Units.mk0 s ns,mem_univ _,?_⟩
    change s^(2^(2+m)-3)=s
    have sz : 1 ≤ 2^m := Nat.one_le_two_pow
    have deg : 2^(2+m)-3=(Fintype.card K-1)*4+1 := by
      rw [pow_add,card]
      norm_num
      omega
    rw [deg,pow_succ,pow_mul,FiniteField.pow_card_sub_one_eq_one _ ns,one_pow,one_mul]
  · intro ins
    obtain ⟨u,_,rfl⟩ := mem_image.mp ins
    exact pow_ne_zero _ u.ne_zero

theorem odd_cutoff {m : ℕ} (hm : 2 ≤ m) (dim : Module.finrank F K=m)
    (odd : Odd m) (z : Fin (2*m-1) → K) :
    coverProbability z 2 ≤ 2/(Fintype.card K:ℝ) := by
  have card : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  have less : Fintype.card (Fin (2*m-1)) < 2*m := by simp;omega
  have h := odd_bound hm dim odd z 2 less (exponent_two_orbit card)
  have hr : coverProbability z 2 ≤ ((Fintype.card K:ℝ)-1)*(1/2:ℝ)^(2*m-1) := by
    unfold coverProbability
    simp only [Fintype.card_fin] at h
    have lifted := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at lifted
    exact lifted
  have poweq : (2:ℝ)^(2*m-1)*2=((2:ℝ)^m)^2 := by
    rw [←pow_succ,←pow_mul]
    congr 1
    omega
  refine hr.trans ?_
  rw [card,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow]
  have pos : 0 < (2:ℝ)^(2*m-1) := by positivity
  have pos' : 0 < (2:ℝ)^m := by positivity
  rw [←div_eq_mul_inv,div_le_div_iff₀ pos pos']
  nlinarith only [poweq,pos']

end Green51CriticalCubicParity

#print axioms Green51CriticalCubicParity.exponent_two_orbit
#print axioms Green51CriticalCubicParity.odd_cutoff
