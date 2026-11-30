import Green86OccupancyBlocks

/-! A bound on the total size of later blocks meeting each parent
gives an exponential moment for the number of covered levels. -/

namespace Green86OccupancyMoment

open Finset Green86OccupancyProduct Green86OccupancyBlocks

variable {X ι : Type*} [DecidableEq X] [LinearOrder ι]

def cost (C : ι → Finset (Finset X)) (I : Finset ι) (P : Finset X) : ℝ :=
  ∑ i ∈ I, ∑ Q ∈ adjacent P (C i), (Q.card:ℝ)

theorem split_sum (C : ι → Finset (Finset X)) (v : ℝ) (I : Finset ι) (P : Finset X) :
    ∑ x ∈ P, weight C v I x =
      P.card + v*∑ i ∈ I, ∑ x ∈ P, if hit (C i) x then weight C v (later I i) x else 0 := by
  classical
  have point (x : X) : weight C v I x =
      1+∑ i ∈ I, v*(if hit (C i) x then weight C v (later I i) x else 0) := by
    unfold weight
    rw [expand]
    congr 1
    apply sum_congr rfl
    intro i _
    split <;> simp_all
  simp_rw [point]
  rw [sum_add_distrib,sum_comm]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  congr 1
  simp_rw [mul_sum]

theorem bounded (C : ι → Finset (Finset X)) {B v : ℝ} (hv : 0≤v)
    (rate : 2*v*B ≤ 1) (I : Finset ι) (P : Finset X)
    (root : cost C I P ≤ B*P.card)
    (child : ∀ i ∈ I, ∀ Q ∈ C i, cost C (later I i) Q ≤ B*Q.card) :
    ∑ x ∈ P, weight C v I x ≤ 2*P.card := by
  classical
  induction I using Finset.strongInductionOn generalizing P with | _ I ih
  have step (i : ι) (hi : i∈I) (Q : Finset X) (hQ : Q∈C i) :
      ∑ x ∈ Q, weight C v (later I i) x ≤ 2*Q.card := by
    have sub : later I i ⊂ I := Finset.ssubset_iff_subset_ne.mpr
      ⟨filter_subset _ _,fun eq => by have h := smaller hi; rw [eq] at h; omega⟩
    apply ih (later I i) sub Q (child i hi Q hQ)
    intro j hj R hR
    obtain ⟨hjI,hij⟩ := mem_filter.mp hj
    rw [later_later hij]
    exact child j hjI R hR
  have wh (i : ι) (hi : i∈I) :
      (∑ x ∈ P, if hit (C i) x then weight C v (later I i) x else 0)
      ≤ 2*∑ Q ∈ adjacent P (C i), (Q.card:ℝ) := by
    apply (hit_sum P (C i) _ (weight_nonneg C hv _)).trans
    rw [mul_sum]
    exact sum_le_sum fun Q hQ => step i hi Q (mem_filter.mp hQ).1
  rw [split_sum]
  have inner := sum_le_sum wh
  rw [←mul_sum] at inner
  have lift := mul_le_mul_of_nonneg_left (inner.trans (mul_le_mul_of_nonneg_left root
    (by norm_num : (0:ℝ) ≤ 2))) hv
  have finish := mul_le_mul_of_nonneg_right rate (by positivity : (0:ℝ) ≤ P.card)
  linarith

end Green86OccupancyMoment

#print axioms Green86OccupancyMoment.cost
#print axioms Green86OccupancyMoment.split_sum
#print axioms Green86OccupancyMoment.bounded
