import Erdos478GapObservableLaw
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Splitting the three-step and four-step gap polynomials forces -23 and -7,
respectively, to be squares in the observation field. -/
namespace Erdos478.OppositeClasses
open Polynomial Finset NumberField SplittingDensity
noncomputable section
variable {K : Type*} [Field K]

theorem cubic_forces_square (sp : ((gapPoly 3).map (Int.castRingHom K)).Splits) :
    IsSquare (-23 : K) := by
  let F : Cubic K := ⟨1,-3,2,-1⟩
  have poly : F.toPoly=(gapPoly 3).map (Int.castRingHom K) := by
    simp only [gapPoly,Polynomial.map_sub,descPochhammer_map,Polynomial.map_one]
    norm_num [F,Cubic.toPoly,descPochhammer,Polynomial.C_ofNat]
    ring
  have idsp : (F.toPoly.map (RingHom.id K)).Splits := by simpa [poly] using sp
  have ha : F.a≠0 := one_ne_zero
  obtain ⟨x,y,z,eq⟩ := (Cubic.splits_iff_roots_eq_three ha).mp idsp
  have h := Cubic.discr_eq_prod_three_roots ha eq
  change F.discr=_ at h
  have val : F.discr=(-23:K) := by norm_num [F,Cubic.discr]
  rw [val] at h
  exact ⟨_,by simpa only [pow_two] using h⟩

def middle (K : Type*) [Field K] : K[X] := X^2-C 3*X+1

theorem quartic_factorization :
    (gapPoly 4).map (Int.castRingHom K)=middle K^2-C 2 := by
  simp only [gapPoly,Polynomial.map_sub,descPochhammer_map,Polynomial.map_one]
  norm_num [middle,descPochhammer,Polynomial.C_ofNat]
  ring

theorem quartic_forces_square (sp : ((gapPoly 4).map (Int.castRingHom K)).Splits) :
    IsSquare (-7 : K) := by
  let F := (gapPoly 4).map (Int.castRingHom K)
  have orig := gap_degree (by decide : 0<4)
  have hd : F.IsMonicOfDegree 4 := ⟨(orig.monic.natDegree_map _).trans orig.natDegree_eq,orig.monic.map _⟩
  obtain ⟨r,rr⟩ := sp.exists_eval_eq_zero (degree_ne_of_natDegree_ne (hd.natDegree_eq.trans_ne (by decide)))
  let s := (middle K).eval r
  have delta : s^2=2 := by
    rw [quartic_factorization,eval_sub,eval_pow,eval_C,sub_eq_zero] at rr
    exact rr
  have prod : F=(middle K-C s)*(middle K+C s) := by
    rw [show F=middle K^2-C 2 from quartic_factorization,←delta]
    rw [Polynomial.C_pow]
    ring
  have d1 : (middle K-C s).natDegree = 2 := by unfold middle; compute_degree!
  have d2 : (middle K+C s).natDegree = 2 := by unfold middle; compute_degree!
  have m1 : (middle K-C s).degree≠0 := by
    intro h
    have he := natDegree_eq_of_degree_eq_some (n:=0) h
    omega
  have m2 : (middle K+C s).degree≠0 := by
    intro h
    have he := natDegree_eq_of_degree_eq_some (n:=0) h
    omega
  obtain ⟨u,hu⟩ := (sp.of_dvd hd.monic.ne_zero (show middle K-C s ∣ F by rw [prod];exact dvd_mul_right ..)).exists_eval_eq_zero m1
  obtain ⟨v,hv⟩ := (sp.of_dvd hd.monic.ne_zero (show middle K+C s ∣ F by rw [prod];exact dvd_mul_left ..)).exists_eval_eq_zero m2
  simp only [middle,eval_sub,eval_add,eval_pow,eval_X,eval_mul,eval_C,eval_one] at hu hv
  have ueq : (2*u-3)^2=5+4*s := by linear_combination 4*hu
  have veq : (2*v-3)^2=5-4*s := by linear_combination 4*hv
  refine ⟨(2*u-3)*(2*v-3),?_⟩
  rw [←sq,mul_pow,ueq,veq]
  linear_combination 16*delta

theorem cubic_negative_class {p : ℕ} (hp : Odd p) (res : p%23=22) :
    ¬IsSquare (-23 : ZMod p) := by
  apply (show ¬IsSquare ((-23:ℤ):ZMod p) → ¬IsSquare (-23 : ZMod p) by simp)
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one
  rw [jacobiSym.mod_right _ hp]
  change jacobiSym (-23) (p%92)= -1
  have rem : p%92=45 ∨ p%92=91 := by obtain ⟨k,h⟩ := hp;omega
  rcases rem with h|h <;> rw [h] <;> norm_num

theorem quartic_negative_class {p : ℕ} (hp : Odd p) (res : p%7=6) :
    ¬IsSquare (-7 : ZMod p) := by
  apply (show ¬IsSquare ((-7:ℤ):ZMod p) → ¬IsSquare (-7 : ZMod p) by simp)
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one
  rw [jacobiSym.mod_right _ hp]
  change jacobiSym (-7) (p%28)= -1
  have rem : p%28=13 ∨ p%28=27 := by obtain ⟨k,h⟩ := hp;omega
  rcases rem with h|h <;> rw [h] <;> norm_num

#print axioms cubic_forces_square
#print axioms middle
#print axioms quartic_factorization
#print axioms quartic_forces_square
#print axioms cubic_negative_class
#print axioms quartic_negative_class
end
end Erdos478.OppositeClasses
