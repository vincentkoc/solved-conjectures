import Green33ReflectionIntersectionCap
import Green33BipartiteTailCharge

/-! Separating high sum fibers in the consecutive-root energy moment. -/
namespace Green33PolynomialReflection
open Finset Green33ReflectionRigidity Green33TranslateOverlap Green33TailEnergy Green33Multiplicity
open Green33BipartiteEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def peak (A : Finset G) := univ.sup (reps A)
noncomputable def high (A : Finset G) (R : ℝ) :=
  univ.filter fun s => 2≤reps A s ∧ R<(reps A s:ℝ)

omit [Fintype G] in
private theorem positive_iff (A : Finset G) (s : G) : 0<reps A s ↔ s∈A+A := by
  change 0<((A ×ˢ A).filter _).card ↔ _
  rw [card_pos]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    obtain ⟨p,e⟩ := mem_filter.mp h
    exact mem_add.mpr ⟨a,(mem_product.mp p).1,b,(mem_product.mp p).2,e⟩
  · rintro h
    obtain ⟨a,ha,b,hb,e⟩ := mem_add.mp h
    exact ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,e⟩⟩

theorem polynomial_upper (A : Finset G) (R : ℝ) (rp : 0≤R) :
    (∑ s,((reps A s:ℝ)-1)*(reps A s-2:ℝ))≤2*((univ\(A+A)).card:ℝ)+R*(tail A:ℝ)+
      (peak A:ℝ)*(∑ s∈high A R,(reps A s:ℝ)) := by
  classical
  let C := high A R
  let r := reps A
  have pt (s : G) : ((r s:ℝ)-1)*((r s:ℝ)-2)≤
      (if s∉A+A then 2 else 0)+R*((r s-2:ℕ):ℝ)+(peak A:ℝ)*(if s∈C then (r s:ℝ) else 0) := by
    have cap : r s≤peak A := le_sup (f:=r) (mem_univ s)
    have char : s∈C ↔ 2≤r s ∧ R<(r s:ℝ) := by simp [C,high,r]
    by_cases low : 2≤r s
    · have hit := (positive_iff A s).mp (show 0<r s by omega)
      rw [if_neg (not_not.mpr hit),zero_add,Nat.cast_sub low,Nat.cast_ofNat]
      have hr : (2:ℝ)≤r s := by exact_mod_cast low
      by_cases member : s∈C
      · rw [if_pos member]
        have b : (r s:ℝ)≤peak A := by exact_mod_cast cap
        nlinarith only [mul_nonneg rp (sub_nonneg.mpr hr),
          mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) (r s)),hr]
      · rw [if_neg member,mul_zero,add_zero]
        have b : (r s:ℝ)≤R := le_of_not_gt fun h => member (char.mpr ⟨low,h⟩)
        exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hr)
    · have nm : s∉C := fun h => low (char.mp h).1
      rw [if_neg nm,mul_zero,add_zero,show r s-2=0 by omega,Nat.cast_zero,mul_zero,add_zero]
      by_cases zero : r s=0
      · have miss : s∉A+A := fun h => (show ¬0<r s by omega) ((positive_iff A s).mpr h)
        simp [zero,miss]
      · have one : r s=1 := by omega
        have hit := (positive_iff A s).mp (show 0<r s by omega)
        simp [one,hit]
  have holes : (∑ s:G,if s∉A+A then (2:ℝ) else 0)=2*((univ\(A+A)).card:ℝ) := by
    rw [←sum_filter];simp [sdiff_eq_filter,mul_comm]
  have sum := sum_le_sum (s:=univ) (fun s _ => pt s)
  simp only [sum_add_distrib,←mul_sum,holes,←Nat.cast_sum,←sum_filter,filter_mem_eq_inter,univ_inter] at sum
  simpa only [Nat.cast_sum,r,C,tail] using sum

theorem high_moment (A : Finset G) (R : ℝ) (rp : 0≤R) :
    ((A.card:ℝ)-1)*(A.card-2:ℝ)≤2*((univ\(A+A)).card:ℝ)+R*(tail A:ℝ)+
      (peak A:ℝ)*(∑ s∈high A R,(reps A s:ℝ)) :=
  (polynomial_floor A).trans (polynomial_upper A R rp)

#print axioms polynomial_upper
#print axioms high_moment
end Green33PolynomialReflection
