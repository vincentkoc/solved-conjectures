import HosoyaColumnResidueWeights

/-! Exponential weights bound the number of columns with few marked prime indices. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Finset
open scoped Classical Function
noncomputable section

def hitCount {ι : Type*} [Fintype ι] {q : ι → ℕ} (x : (i : ι) → ZMod (q i)) : ℕ :=
  (Finset.univ.filter (fun i => marked (x i))).card

theorem weight_at_column {ι : Type*} [Fintype ι] {q : ι → ℕ} (x : (i : ι) → ZMod (q i)) :
    ∏ i,halfWeight (x i)=1/(2:ℝ)^(hitCount x) := by
  simp only [halfWeight,←Finset.prod_filter,Finset.prod_const,hitCount,one_div_pow]

theorem low_hit_pointwise {ι : Type*} [Fintype ι] {q : ι → ℕ} (k : ℕ) (x : (i : ι) → ZMod (q i)) :
    (if hitCount x<k then (1:ℝ) else 0)≤(2:ℝ)^k*∏ i,halfWeight (x i) := by
  rw [weight_at_column,←div_eq_mul_one_div]
  by_cases h : hitCount x<k
  · simp only [if_pos h]
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [one_mul] using pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) h.le
  · simp only [if_neg h]
    positivity

theorem low_hit_count {ι : Type*} [Fintype ι] (q : ι → ℕ) [∀ i,NeZero (q i)]
    [NeZero (∏ i,q i)] (large : ∀ i, 1<q i) (cop : Pairwise (Nat.Coprime.onFun q)) (k : ℕ) :
    (((Finset.univ : Finset (ZMod (∏ i,q i))).filter
      (fun x => hitCount (ZMod.prodEquivPi q cop x)<k)).card:ℝ) ≤
      (2:ℝ)^k*∏ i,((q i:ℝ)-1) := by
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => low_hit_pointwise k (ZMod.prodEquivPi q cop x))
  rw [←Finset.mul_sum,weighted_cycle q large cop] at le
  simpa only [Finset.sum_boole] using le

#print axioms low_hit_pointwise
#print axioms low_hit_count
end
end Arxiv.«2211.10788».DeterminantRows
