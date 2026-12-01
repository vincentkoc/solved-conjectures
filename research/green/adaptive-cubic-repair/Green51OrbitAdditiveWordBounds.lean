import Green51PowerOrbitPairFractions
import Green51SparseOrbitLabelLaw

/-! # Zero-sum words of arbitrary length in the power image -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51PowerOrbitOptima
open scoped Classical BigOperators

namespace Green51AdaptiveShearRepair

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def wordWeight (H : Finset K) (r : ℕ) (a : K) : ℝ :=
  ∑ x : Fin r → H,if (∑ i,(x i:K))+a=0 then 1 else 0

theorem word_zero (H : Finset K) (a : K) : wordWeight H 0 a=if a=0 then 1 else 0 := by
  simp [wordWeight]

theorem word_succ (H : Finset K) (r : ℕ) (a : K) :
    wordWeight H (r+1) a=∑ s∈H,wordWeight H r (s+a) := by
  classical
  let test := fun x : Fin (r+1) → H => if (∑ i,(x i:K))+a=0 then (1:ℝ) else 0
  change (∑ x,test x)=_
  rw [←(Fin.consEquiv (fun _ : Fin (r+1) => H)).sum_comp test,Fintype.sum_prod_type]
  conv_rhs => rw [←Finset.sum_coe_sort]
  apply sum_congr rfl
  intro s _
  unfold wordWeight
  apply sum_congr rfl
  intro x _
  simp [test,Fin.sum_univ_succ,add_comm,add_left_comm,add_assoc]

theorem weight_three (H : Finset K) (a : K) : wordWeight H 3 a=(tripleCount H a:ℝ) := by
  change wordWeight H (((0+1)+1)+1) a=_
  simp only [word_succ,word_zero,tripleCount,Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_zero]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  simp only [add_comm,add_left_comm,add_assoc]

theorem orbit_word_bound {j : ℕ} (pos : 0<j) (k : ℕ) (a : K) :
    let H := orbit K j
    wordWeight H (k+3) a≤(H.card:ℝ)^(k+2)*((H.card:ℝ)/Fintype.card K+Real.sqrt (Fintype.card K)/H.card) := by
  let H := orbit K j
  let err := ((H.card:ℝ)/Fintype.card K+Real.sqrt (Fintype.card K)/H.card)
  change wordWeight H (k+3) a≤(H.card:ℝ)^(k+2)*err
  induction k generalizing a with
  | zero =>
    rw [weight_three]
    have hh : 0 < (H.card:ℝ) := by exact_mod_cast card_pos.mpr (orbit_nonempty _)
    have bd := (div_le_iff₀ (sq_pos_of_pos hh)).mp (orbit_pair_fraction (K:=K) pos a)
    simpa only [Nat.zero_add,mul_comm] using bd
  | succ k ih =>
    rw [show k+1+3=k+3+1 by omega,word_succ]
    calc
      _ ≤ ∑ _∈H,(H.card:ℝ)^(k+2)*err := sum_le_sum (fun s _ => ih (s+a))
      _ = _ := by simp only [sum_const,nsmul_eq_mul];rw [show k+1+2=k+2+1 by omega,pow_succ];ring

end Green51AdaptiveShearRepair

#print axioms Green51AdaptiveShearRepair.wordWeight
#print axioms Green51AdaptiveShearRepair.word_zero
#print axioms Green51AdaptiveShearRepair.word_succ
#print axioms Green51AdaptiveShearRepair.weight_three
#print axioms Green51AdaptiveShearRepair.orbit_word_bound
