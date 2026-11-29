import Green53HeavyRowVariance
import Green53RestrictedRowCardinality

/-! # Variance of the discarded coordinate readings on the original uniform cube -/

open scoped Pointwise

namespace Green53ExceptionalColumns
open Finset Green53WalshSyndromeCounts Green53SparseFrameReadings Green53HeavyBasisWindows
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J]

theorem discarded_energy (b : V J ≃ₗ[F] V J) (c:V J) (S:Finset J) :
    ∑ x:V J,(partialSum (Sᶜ : Finset J) c (b x))^2 =
      ((Sᶜ : Finset J).card:ℝ)*2^Fintype.card J :=
  ((b.toEquiv.sum_comp (fun y => (partialSum (Sᶜ : Finset J) c y)^2))).trans (partial_variance _ _)

noncomputable def dropped (b:I → V J ≃ₗ[F] V J) (c:I → V J) (S:I → Finset J) (u:ℝ) :=
  univ.filter (fun x:V J => ∃ i, u≤|partialSum ((S i)ᶜ : Finset J) (c i) (b i x)|)

theorem mem_dropped (b:I → V J ≃ₗ[F] V J) (c:I → V J) (S:I → Finset J) (u:ℝ) (x:V J) :
    x∈dropped b c S u ↔ ∃ i,u≤|partialSum ((S i)ᶜ : Finset J) (c i) (b i x)| := by
  classical
  simp [dropped]

theorem tail_energy (b:I → V J ≃ₗ[F] V J) (c:I → V J) (S:I → Finset J) (u:ℝ) (up:0≤u)
    (H:ℕ) (bd:∀ i,((S i)ᶜ : Finset J).card≤H) :
    ((dropped b c S u).card:ℝ)*u^2≤(Fintype.card I:ℝ)*H*2^Fintype.card J := by
  classical
  let E := fun x:V J => ∑ i,(partialSum ((S i)ᶜ : Finset J) (c i) (b i x))^2
  have nonneg (x) : 0≤E x := sum_nonneg fun _ _ => sq_nonneg _
  have charge (x) (hx:x∈dropped b c S u) : u^2≤E x := by
    obtain ⟨i,hi⟩ := (mem_filter.mp hx).2
    have h := pow_le_pow_left₀ up hi 2
    rw [sq_abs] at h
    exact h.trans (single_le_sum (f:=fun i => (partialSum ((S i)ᶜ : Finset J) (c i) (b i x))^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
  calc
    _ = ∑ _x∈dropped b c S u,u^2 := by simp
    _ ≤ ∑ x∈dropped b c S u,E x := sum_le_sum charge
    _ ≤ ∑ x,E x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => nonneg x)
    _ = ∑ i:I,((S i)ᶜ.card:ℝ)*2^Fintype.card J := by
      dsimp only [E]
      rw [sum_comm]
      simp only [discarded_energy]
    _ ≤ ∑ _i:I,(H:ℝ)*2^Fintype.card J := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast bd i) (by positivity)
    _ = _ := by simp [mul_assoc]
end Green53ExceptionalColumns

#print axioms Green53ExceptionalColumns.discarded_energy
#print axioms Green53ExceptionalColumns.dropped
#print axioms Green53ExceptionalColumns.mem_dropped
#print axioms Green53ExceptionalColumns.tail_energy
