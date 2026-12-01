import Green51TracePairOrthogonality
import Green51ReciprocalGraphEnergy

/-! # A fourth moment for binary Kloosterman sums -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51QuarticGraphs

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def kloosterman (f : K×K) : ℤ := ∑ x : Kˣ,charPair f (point x)

def pairPoint (p : Kˣ×Kˣ) := point p.1+point p.2

private theorem ordered_square {T : Type*} [Fintype T] (v : T → ℤ) :
    (∑ i,v i)^2 = ∑ p : T×T,v p.1*v p.2 := by
  rw [Fintype.sum_prod_type,sq,Finset.sum_mul_sum]

theorem fourth_expansion (f : K×K) :
    (kloosterman f)^4 =
      ∑ e : (Kˣ×Kˣ)×(Kˣ×Kˣ),charPair f (pairPoint e.1+pairPoint e.2) := by
  classical
  have sq' : (kloosterman f)^2=∑ p : Kˣ×Kˣ,charPair f (pairPoint p) := by
    rw [kloosterman,ordered_square (fun x : Kˣ => charPair f (point x))]
    simp only [pairPoint,char_add]
  rw [show (kloosterman f)^4=((kloosterman f)^2)^2 by ring,sq',ordered_square (fun p : Kˣ×Kˣ => charPair f (pairPoint p))]
  simp only [char_add]

theorem fourth_moment :
    (∑ f : K×K,(kloosterman f)^4) ≤ 3*(Fintype.card K : ℤ)^2*(Fintype.card Kˣ : ℤ)^2 := by
  classical
  let Q : ℤ := (Fintype.card K : ℤ)^2
  have zero (p r : Kˣ×Kˣ) : pairPoint p+pairPoint r=0 ↔ pairPoint p=pairPoint r := by
    constructor
    · intro eq
      exact add_right_cancel (eq.trans (ZModModule.add_self (pairPoint r)).symm)
    · rintro h;rw [h,ZModModule.add_self]
  have count (p : Kˣ×Kˣ) :
      (∑ r : Kˣ×Kˣ,if pairPoint p+pairPoint r=0 then Q else 0)=(collisions p.1 p.2).card*Q := by
    have eq : collisions p.1 p.2=univ.filter (fun r : Kˣ×Kˣ => pairPoint p=pairPoint r) := by
      ext r
      constructor <;> intro h <;> exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    simp only [zero,eq,sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  have ident : (∑ f : K×K,(kloosterman f)^4) =
      (∑ p : Kˣ×Kˣ,((collisions p.1 p.2).card:ℤ))*Q := by
    simp_rw [fourth_expansion]
    rw [sum_comm]
    simp_rw [pair_orthogonal]
    change (∑ e : (Kˣ×Kˣ)×(Kˣ×Kˣ),if pairPoint e.1+pairPoint e.2=0 then Q else 0)=_
    rw [Fintype.sum_prod_type]
    simp only [count,sum_mul]
  rw [ident,Fintype.sum_prod_type]
  have h : (∑ x : Kˣ,∑ y : Kˣ,((collisions x y).card:ℤ)) ≤ 3*(Fintype.card Kˣ : ℤ)^2 := by
    exact_mod_cast (reciprocal_energy (K := K))
  have hq : 0 ≤ Q := by dsimp [Q];positivity
  calc _ ≤ (3*(Fintype.card Kˣ:ℤ)^2)*Q := mul_le_mul_of_nonneg_right h hq
       _ = _ := by dsimp [Q];ring

end Green51QuarticGraphs

#print axioms Green51QuarticGraphs.fourth_expansion
#print axioms Green51QuarticGraphs.fourth_moment
