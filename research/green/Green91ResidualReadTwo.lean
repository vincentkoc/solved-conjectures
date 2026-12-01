import Green91UniformTranscriptTail
import Green91AdaptiveQueryCylinder
import Green39RegularReadFamilies

/-! # A read-two upper tail for friendly-vertex indicators on a residual edge cube -/

open Finset Real Green91UniformTranscriptTail Green91AdaptiveQueryCylinder

namespace Green91ResidualReadTwo

variable {X J : Type*} [DecidableEq X] [Fintype J] [DecidableEq J]

theorem half_avg (S : Finset X) (f : Finset X → ℝ) :
    Green39WeightedSubsetAverage.avg (1/2) (1/2) S f = cube S ∅ f := by
  unfold Green39WeightedSubsetAverage.avg cube
  simp only [union_empty,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A ha
  have h := Finset.card_le_card (mem_powerset.1 ha)
  rw [← pow_add,Nat.add_sub_of_le h,one_div_pow]
  ring

theorem cube_exp_flag (S : Finset X) (p : Finset X → Prop) (t : ℝ) :
    cube S ∅ (fun A => Real.exp (t*flag (p A))) =
      1 + (Real.exp t-1) * cube S ∅ (fun A => flag (p A)) := by
  classical
  have he (A : Finset X) : Real.exp (t*flag (p A)) = 1+(Real.exp t-1)*flag (p A) := by
    by_cases h : p A <;> simp [flag,h]
  simp only [cube,union_empty,he,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one]
  field_simp

theorem read_two_mgf (D : X → Finset J) (hd : ∀ x, (D x).card = 2)
    (S : Finset X) (P : J → Finset X → Prop)
    (reads : ∀ x j, j ∉ D x → ∀ A, P j (insert x A) ↔ P j A) (t : ℝ) :
    cube S ∅ (fun A => Real.exp (t*∑ j, flag (P j A))) ≤
      Real.exp (((Real.exp (2*t)-1)/2)*∑ j, cube S ∅ (fun A => flag (P j A))) := by
  classical
  let F (j : J) (A : Finset X) := Real.exp ((2*t)*flag (P j A))
  have h := Green39RegularReadFamilies.product_bound D (p := 1/2) (q := 1/2) (w := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x => by rw [hd];norm_num)
    S F (fun _ _ => (Real.exp_pos _).le)
    (fun x j hj A => by simp only [F,propext (reads x j hj A)])
  simp_rw [half_avg] at h
  have left (A : Finset X) : (∏ j, F j A ^ (1/2:ℝ)) = Real.exp (t*∑ j, flag (P j A)) := by
    dsimp only [F]
    simp_rw [← Real.exp_mul]
    rw [← Real.exp_sum,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [left] at h
  refine h.trans ?_
  rw [Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_le_prod (fun j _ => Real.rpow_nonneg ?_ _) (fun j _ => ?_)
  · unfold cube
    positivity
  · dsimp only [F]
    rw [cube_exp_flag]
    have hb := Real.add_one_le_exp ((Real.exp (2*t)-1)*cube S ∅ (fun A => flag (P j A)))
    calc
      _ ≤ (Real.exp ((Real.exp (2*t)-1)*cube S ∅ (fun A => flag (P j A))))^(1/2:ℝ) := by
        apply Real.rpow_le_rpow _ (by linarith only [hb]) (by norm_num)
        rw [← cube_exp_flag]; unfold cube; positivity
      _ = _ := by rw [← Real.exp_mul]; congr 1;ring

#print axioms read_two_mgf
end Green91ResidualReadTwo
