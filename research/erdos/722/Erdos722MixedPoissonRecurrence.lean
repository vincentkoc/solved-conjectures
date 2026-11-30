import Erdos722MixedPoissonForcing

/-! The contribution of one forcing rule to the Poisson recurrence for a total
count. Each rule may have its own orbit size and act on a different kind of mark. -/
namespace Erdos722.PrescribedInvolution
open Finset PoissonOverlap
open scoped Classical
noncomputable section
variable {Ω I J : Type*} [Fintype Ω]

def weightedHit (W N : Ω → ℕ) (j : ℕ) : ℝ :=
  ∑ w : Ω,(W w:ℝ)*(if N w=j then 1 else 0)

def forcingCost (P : Finset I) (T : Finset J) (F : I → J → Ω → Ω) (N : Ω → ℕ) : ℝ :=
  ∑ i∈P,∑ t∈T,∑ w : Ω,|(N w:ℝ)+1-N (F i t w)|

theorem shape_residual_bound (P : Finset I) (T : Finset J) (F : I → J → Ω → Ω)
    (W N : Ω → ℕ) {C : ℝ} (pos : 0<C)
    (test : ∀ f : Ω → ℝ,(∑ i∈P,∑ t∈T,∑ w : Ω,f (F i t w))=C*∑ w : Ω,(W w:ℝ)*f w)
    (S : Finset ℕ) :
    ∑ j∈S,|weightedHit W N (j+1)-(P.card*T.card/C)*histogram N j|≤2*forcingCost P T F N/C := by
  let cost (i : I) (t : J) (j : ℕ) := histogram (fun w => N (F i t w)) (j+1)-histogram N j
  have id (j : ℕ) : C*(weightedHit W N (j+1)-(P.card*T.card/C)*histogram N j)=
      ∑ i∈P,∑ t∈T,cost i t j := by
    have force := test (fun w => if N w=j+1 then 1 else 0)
    have raw : (∑ i∈P,∑ t∈T,histogram (fun w => N (F i t w)) (j+1))=C*weightedHit W N (j+1) := force
    simp only [cost,sum_sub_distrib,sum_const,nsmul_eq_mul,raw]
    field_simp
  have bound : ∑ j∈S,|∑ i∈P,∑ t∈T,cost i t j|≤2*forcingCost P T F N := calc
    _ ≤ ∑ j∈S,∑ i∈P,∑ t∈T,|cost i t j| :=
      sum_le_sum fun _ _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ = ∑ i∈P,∑ t∈T,∑ j∈S,|cost i t j| := by
      rw [sum_comm]
      simp_rw [sum_comm (s:=S) (t:=T)]
    _ ≤ ∑ i∈P,∑ t∈T,2*∑ w : Ω,|(N w:ℝ)+1-N (F i t w)| :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => shifted_histogram_bound _ _ _
    _ = _ := by simp only [forcingCost,mul_sum]
  apply (le_div_iff₀ pos).mpr
  rw [mul_comm,mul_sum]
  simpa only [←id,abs_mul,abs_of_pos pos] using bound

theorem weighted_hit_sum (W Z : Ω → ℕ) (j : ℕ) :
    weightedHit W (fun w => W w+Z w) (j+1)+weightedHit Z (fun w => W w+Z w) (j+1)=
      ((j:ℝ)+1)*histogram (fun w => W w+Z w) (j+1) := by
  rw [weightedHit,weightedHit,←sum_add_distrib,histogram,mul_sum]
  apply sum_congr rfl
  intro w _
  by_cases eq : W w+Z w=j+1
  · simpa only [eq,if_true,mul_one] using (Nat.cast_add (R:=ℝ) (W w) (Z w)).symm.trans
      ((congrArg (Nat.cast : ℕ → ℝ) eq).trans (by push_cast; rfl))
  · simp [eq]

#print axioms weightedHit
#print axioms forcingCost
#print axioms shape_residual_bound
#print axioms weighted_hit_sum
end
end Erdos722.PrescribedInvolution
