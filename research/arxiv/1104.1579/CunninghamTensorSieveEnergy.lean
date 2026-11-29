import Mathlib

/-! A complete product of residue rings makes distinct centered sieve products orthogonal. -/

namespace CunninghamChain.CyclicSieve

open Finset

def tensor {ι : Type*} {α : ι → Type*} (T : Finset ι) (v : (i : ι) → α i → ℝ)
    (x : (i : ι) → α i) : ℝ := ∏ i ∈ T, v i (x i)

/-- Complete-period second moment for a squarefree sieve amplifier. -/
theorem tensor_energy {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (v : (i : ι) → α i → ℝ) (w : ι → ℝ)
    (center : ∀ i, ∑ a, v i a = 0)
    (energy : ∀ i, ∑ a, (v i a)^2 = Fintype.card (α i)*w i)
    (D : Finset (Finset ι)) :
    ∑ x : ((i : ι) → α i), (∑ T ∈ D, tensor T v x)^2 =
      (∏ i, (Fintype.card (α i):ℝ)) * ∑ T ∈ D, ∏ i ∈ T, w i := by
  classical
  let single (T : Finset ι) (i : ι) (a : α i) := if i ∈ T then v i a else 1
  have allprod (T : Finset ι) (x : (i : ι) → α i) :
      tensor T v x = ∏ i, single T i (x i) := by
    rw [← Finset.prod_filter]
    simp [tensor]
  have pair (T U : Finset ι) :
      (∑ x : ((i : ι) → α i), tensor T v x * tensor U v x) =
        if T = U then (∏ i, (Fintype.card (α i):ℝ)) * ∏ i ∈ T, w i else 0 := by
    simp only [allprod,← prod_mul_distrib]
    rw [show (∑ x : ((i : ι) → α i), ∏ i, single T i (x i)*single U i (x i)) =
        ∏ i, ∑ a : α i, single T i a * single U i a from by
      simpa using (prod_univ_sum (fun i : ι => (univ : Finset (α i)))
        (fun i a => single T i a*single U i a)).symm]
    by_cases eq : T=U
    · subst U
      rw [if_pos rfl]
      have local_eq (i : ι) : (∑ a : α i, single T i a*single T i a) =
          Fintype.card (α i) * (if i ∈ T then w i else 1) := by
        by_cases hi : i∈T
        · simpa [single,hi,sq] using energy i
        · simp [single,hi]
      simp_rw [local_eq]
      rw [prod_mul_distrib,← Finset.prod_filter]
      simp
    · rw [if_neg eq]
      obtain ⟨i,ne⟩ : ∃ i, ¬ (i∈T ↔ i∈U) := by
        by_contra! all
        exact eq (Finset.ext all)
      apply prod_eq_zero (mem_univ i)
      by_cases ht : i∈T
      · have hu : i∉U := fun hu => ne (iff_of_true ht hu)
        simpa [single,ht,hu] using center i
      · have hu : i∈U := by tauto
        simpa [single,ht,hu] using center i
  simp only [sq,sum_mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ T ∈ D, ∑ U ∈ D, ∑ x, tensor T v x * tensor U v x := by
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp only [pair]; simp [← mul_sum]

end CunninghamChain.CyclicSieve

#print axioms CunninghamChain.CyclicSieve.tensor_energy
