import Green51ReciprocalEllipticSlices
import Green51ReciprocalFourthMoment

/-! # Binary Kloosterman sums as elliptic point counts -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs
open scoped Classical

namespace Green51QuarticElliptic

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem point_count_slices (W : WeierstrassCurve K) [W.IsElliptic] [Fintype W.toAffine.Point] :
    (Fintype.card W.toAffine.Point : ℤ)=1+∑ x : K,((univ.filter (fun y : K => W.toAffine.Equation x y)).card : ℤ) := by
  classical
  let e : W.toAffine.Point ≃ Option {xy : K×K // W.toAffine.Nonsingular xy.1 xy.2} := W.toAffine.nonsingularPointEquiv
  have C := Fintype.card_congr e
  have fibres :
    ((univ.filter (fun p : K×K => W.toAffine.Nonsingular p.1 p.2)).card : ℤ)=
      ∑ x : K,((univ.filter (fun y : K => W.toAffine.Equation x y)).card : ℤ) := by
    calc _ = ∑ p : K×K,if W.toAffine.Equation p.1 p.2 then (1:ℤ) else 0 := by
               simp [sum_ite,WeierstrassCurve.Affine.equation_iff_nonsingular]
         _ = _ := by rw [Fintype.sum_prod_type];simp [sum_ite]
  have eq : Fintype.card W.toAffine.Point=(univ.filter (fun p : K×K => W.toAffine.Nonsingular p.1 p.2)).card+1 := by
    simpa [Fintype.card_subtype] using C
  rw [eq,Nat.cast_add,Nat.cast_one,fibres,add_comm]

theorem unit_split (f : K → ℤ) : (∑ x : K,f x)=f 0+∑ x : Kˣ,f x.val := by
  classical
  let e : Option Kˣ ≃ K := WithZero.withZeroUnitsEquiv.toEquiv
  rw [←Equiv.sum_comp e]
  change (∑ x : Option Kˣ,f (e x))=_
  rw [Fintype.sum_option]
  rfl

theorem count_relation {c : K} (nc : c≠0) [Fintype (binaryCurve c).toAffine.Point] :
    (Fintype.card (binaryCurve c).toAffine.Point : ℤ)=(Fintype.card K : ℤ)+1+kloosterman (1,c) := by
  classical
  letI := elliptic nc
  have row (x : Kˣ) := horizontal_count c (x:K) x.ne_zero
  rw [point_count_slices,unit_split,vertical_count]
  simp_rw [row]
  rw [sum_add_distrib]
  have co (x : Kˣ) : additive ((x:K)+c/(x:K))=charPair (1,c) (point x) := by
    simp [charPair,point,div_eq_mul_inv]
  simp_rw [co]
  rw [←kloosterman]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,Nat.cast_one]
  have h : Fintype.card Kˣ+1=Fintype.card K := by rw [Fintype.card_units,Nat.sub_add_cancel Fintype.card_pos]
  omega

end Green51QuarticElliptic

#print axioms Green51QuarticElliptic.point_count_slices
#print axioms Green51QuarticElliptic.unit_split
#print axioms Green51QuarticElliptic.count_relation
