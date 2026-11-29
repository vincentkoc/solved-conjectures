import HosoyaPrimeGcdHistograms

/-! Probabilities of arbitrary sets of gcd values as continuous
linear functionals on the space of histograms. -/
namespace Arxiv.«2211.10788».ShiftedGcdLaw
open Finset Filter Topology
open scoped Classical
noncomputable section

def eventMass (S : Set ℕ) : Histogram →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v => ∑' k, S.indicator (fun i => v i) k
      map_add' := by
        intro v w
        rw [←Summable.tsum_add ((lp.memℓp v).summable_of_one.indicator S)
          ((lp.memℓp w).summable_of_one.indicator S)]
        congr 1
        funext k
        by_cases h : k∈S <;> simp [h]
      map_smul' := by
        intro c v
        change (∑' k, S.indicator (fun i => (c • v) i) k)=c • ∑' k,S.indicator (fun i => v i) k
        rw [←(((lp.memℓp v).summable_of_one.indicator S).tsum_const_smul c)]
        congr 1
        funext k
        by_cases h : k∈S <;> simp [h] }
    1 (fun v => by
      have sumNorm : Summable (fun i => ‖v i‖) := by simpa using (lp.memℓp v).summable (by norm_num)
      have per (k : ℕ) : ‖S.indicator (fun i => v i) k‖≤‖v k‖ := by
        by_cases h : k∈S <;> simp [h]
      have sumI := sumNorm.of_nonneg_of_le (fun _ => norm_nonneg _) per
      change ‖∑' k,S.indicator (fun i => v i) k‖ ≤ 1*‖v‖
      rw [one_mul]
      exact (norm_tsum_le_tsum_norm sumI).trans ((sumI.tsum_le_tsum per sumNorm).trans_eq
        (by simpa using (lp.hasSum_norm (by norm_num) v).tsum_eq)))

theorem event_atom (S : Set ℕ) (k : ℕ) : eventMass S (atom k)=if k∈S then 1 else 0 := by
  change (∑' i,S.indicator (fun n => atom k n) i)=_
  have point (i : ℕ) : S.indicator (fun n => atom k n) i=
      if i=k then (if k∈S then 1 else 0) else 0 := by
    by_cases eq : i=k <;> by_cases h : i∈S <;> simp_all [atom_val]
  simp only [point,tsum_ite_eq]

theorem event_histogram (S : Set ℕ) (T : Finset ℕ) (f : ℕ→ℕ) :
    eventMass S (histogram T f)=((T.filter fun n => f n∈S).card:ℝ)/T.card := by
  simp [histogram,map_sum,event_atom,div_eq_inv_mul]

#print axioms event_histogram
end
end Arxiv.«2211.10788».ShiftedGcdLaw
