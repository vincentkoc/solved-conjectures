import Erdos722CriticalCouplingTotals
import Erdos722CoupledOverlapHistograms

/-! All atom errors in the size-bias recurrence are controlled by the same coupling. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv GlobalOverlap
noncomputable section

private theorem step_cost (a b : ℕ) :
    (if a=b then (0:ℝ) else 1) ≤ |(a:ℝ)-b| := by
  split
  · exact abs_nonneg _
  · rename_i ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · have h : (a:ℝ)+1≤b := by exact_mod_cast lt
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h : (b:ℝ)+1≤a := by exact_mod_cast gt
      rw [abs_of_nonneg (by linarith)]
      linarith

theorem shifted_histogram_bound {Ω : Type*} [Fintype Ω] (X Y : Ω → ℕ) (S : Finset ℕ) :
    ∑ j∈S, |histogram Y (j+1)-histogram X j| ≤
      2*∑ a : Ω, |(X a:ℝ)+1-Y a| := by
  let W := fun a => X a+1
  have shifted (j : ℕ) : histogram W (j+1)=histogram X j := by simp [histogram,W]
  calc
    _ = ∑ i∈S.image Nat.succ, |histogram Y i-histogram W i| := by
      rw [sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
      simp only [Nat.succ_eq_add_one,shifted]
    _ ≤ _ := (histogram_difference Y W _).trans (by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : 0≤(2:ℝ))
      apply sum_le_sum
      intro a _
      have h := step_cost (W a) (Y a)
      simpa only [eq_comm (a:=Y a) (b:=W a),W,Nat.cast_add,Nat.cast_one] using h)

private theorem weighted_atom {Ω : Type*} [Fintype Ω] (X : Ω → ℕ) (m : ℕ) :
    (∑ a : Ω,(X a:ℝ)*(if X a=m then 1 else 0)) = (m:ℝ)*histogram X m := by
  rw [histogram,mul_sum]
  apply sum_congr rfl
  intro a _
  split <;> simp_all

theorem forced_atom_identity {v k : ℕ} {D T : Finset (Finset (Fin v))}
    (d : ∀ A∈D,A.card=k) (t : ∀ B∈T,B.card=k) (j : ℕ) :
    (v.choose k:ℝ)*((j:ℝ)+1)*histogram (common D T) (j+1)-
      D.card*T.card*histogram (common D T) j =
    ∑ A∈D,∑ B∈T,(histogram (fun g => common D T (forceBlock A B g)) (j+1)-histogram (common D T) j) := by
  simp_rw [sum_sub_distrib]
  have law := common_size_bias d t (fun n => if n=j+1 then 1 else 0)
  rw [weighted_atom] at law
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at law
  simp only [sum_const,nsmul_eq_mul]
  change _ = (∑ A∈D,∑ B∈T,∑ g : Perm (Fin v), (if common D T (forceBlock A B g)=j+1 then (1:ℝ) else 0))-_
  rw [law]
  ring

theorem finite_atom_error {v k : ℕ} {D T : Finset (Finset (Fin v))}
    (d : ∀ A∈D,A.card=k) (t : ∀ B∈T,B.card=k) (S : Finset ℕ) :
    ∑ j∈S, |(v.choose k:ℝ)*((j:ℝ)+1)*histogram (common D T) (j+1)-
      D.card*T.card*histogram (common D T) j| ≤ 2*couplingError D T := by
  let a (A B : Finset (Fin v)) (j : ℕ) :=
    histogram (fun g => common D T (forceBlock A B g)) (j+1)-histogram (common D T) j
  simp_rw [forced_atom_identity d t]
  calc
    _ ≤ ∑ j∈S,∑ A∈D,∑ B∈T,|a A B j| := by
      apply sum_le_sum
      intro j _
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A _ => abs_sum_le_sum_abs _ _)
    _ = ∑ A∈D,∑ B∈T,∑ j∈S,|a A B j| := by
      rw [sum_comm]
      simp_rw [sum_comm (s:=S) (t:=T)]
    _ ≤ ∑ A∈D,∑ B∈T,2*∑ g : Perm (Fin v),|(common D T g:ℝ)+1-common D T (forceBlock A B g)| :=
      sum_le_sum fun A _ => sum_le_sum fun B _ => shifted_histogram_bound _ _ _
    _ = _ := by simp only [couplingError,mul_sum]

#print axioms shifted_histogram_bound
#print axioms forced_atom_identity
#print axioms finite_atom_error
end
end Erdos722.PoissonOverlap