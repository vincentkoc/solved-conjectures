import Erdos478GapSplittingDegrees
import Mathlib.NumberTheory.SumPrimeReciprocals

/-! Fixed progression means and the variance of a finite count of prime divisors of q−1. -/
namespace CunninghamChain.JonesSmoothOrders
open Polynomial Finset Filter Topology Erdos478.SplittingDensity Erdos478.RootMoments
open scoped Classical
noncomputable section

def progression (m : ℕ) : ℕ → ℝ := event (fun q => m ∣ q-1)
def weight (m : ℕ) : ℝ := (m.totient:ℝ)⁻¹

theorem progression_mean (A : PrimeAverage) {m : ℕ} (hm : 0<m) :
    Tendsto (fun X => A.avg X (progression m)) atTop (𝓝 (weight m)) := by
  have ht : test m ∅=cyclotomic m ℤ := by simp [test,factors]
  let F := (test m ∅).map (Int.castRingHom ℚ)
  have hf : F=cyclotomic m ℚ := by simp [F,ht]
  have irr : Irreducible F := hf ▸ cyclotomic.irreducible_rat hm
  have dl := irr.natDegree_dvd_finrank (SplittingField.splits F)
  have hd : F.natDegree=m.totient := hf ▸ natDegree_cyclotomic m ℚ
  have pos := Module.finrank_pos (R:=ℚ) (M:=F.SplittingField)
  have upper := field_degree_bound hm (∅:Finset ℕ) (by simp)
  have he : Module.finrank ℚ (SplitField (test m ∅))=m.totient :=
    le_antisymm (by simpa using upper) (hd ▸ Nat.le_of_dvd pos dl)
  have H : complete m ∅=(fun q => m ∣ q-1) := by funext q; simp [complete]
  simpa only [progression,H,splitDensity,weight,he] using
    complete_mean A hm (S:=∅) (by simp)

private theorem pair_mean (A : PrimeAverage) {i j : Nat.Primes} (h : i≠j) :
    Tendsto (fun X => A.avg X (progression i*progression j)) atTop (𝓝 (weight i*weight j)) := by
  have hc : i.val.Coprime j.val := (Nat.coprime_primes i.property j.property).mpr
    (fun e => h (Subtype.ext e))
  have ev : progression i*progression j=progression (i.val*j.val) := by
    funext q
    simp only [Pi.mul_apply,progression,event]
    have both : i.val*j.val ∣ q-1 ↔ i.val ∣ q-1 ∧ j.val ∣ q-1 :=
      ⟨fun e => ⟨(dvd_mul_right ..).trans e,(dvd_mul_left ..).trans e⟩,
        fun e => hc.mul_dvd_of_dvd_of_dvd e.1 e.2⟩
    by_cases a : i.val ∣ q-1 <;> by_cases b : j.val ∣ q-1 <;> simp [both,a,b]
  rw [ev]
  simpa [weight,Nat.totient_mul hc,mul_comm] using progression_mean A (Nat.mul_pos i.property.pos j.property.pos)

def meanSize (s : Finset Nat.Primes) : ℝ := ∑ i ∈ s, weight i
def count (s : Finset Nat.Primes) (q : ℕ) : ℝ := ∑ i ∈ s, progression i q
def variance (s : Finset Nat.Primes) : ℝ := ∑ i ∈ s, (weight i-(weight i)^2)

private def centeredPair (i j : Nat.Primes) : ℕ → ℝ :=
  progression i * progression j - weight j • progression i -
    weight i • progression j + (weight i*weight j) • 1

private theorem centered_mean (A : PrimeAverage) (i j : Nat.Primes) :
    Tendsto (fun X => A.avg X (centeredPair i j)) atTop
      (𝓝 (if i=j then weight i-(weight i)^2 else 0)) := by
  simp only [centeredPair,map_add,map_sub,map_smul,smul_eq_mul]
  have H₁ := (progression_mean A i.property.pos).const_mul (weight j)
  have H₂ := (progression_mean A j.property.pos).const_mul (weight i)
  have H₃ := (constant_mean A).const_mul (weight i*weight j)
  by_cases h : i=j
  · subst j
    have idem : progression i*progression i=progression i := by
      funext q; simp only [Pi.mul_apply,progression,event]; split_ifs <;> norm_num
    rw [if_pos rfl,idem]
    convert (((progression_mean A i.property.pos).sub H₁).sub H₂).add H₃ using 2; ring
  · rw [if_neg h]
    convert (((pair_mean A h).sub H₁).sub H₂).add H₃ using 2; ring

/-- Pairwise independence of distinct divisibility conditions computes the variance exactly. -/
theorem count_variance (A : PrimeAverage) (s : Finset Nat.Primes) :
    Tendsto (fun X => A.avg X (fun q => (count s q-meanSize s)^2)) atTop (𝓝 (variance s)) := by
  let C := ∑ i ∈ s, ∑ j ∈ s, centeredPair i j
  have lim : Tendsto (fun X => A.avg X C) atTop (𝓝 (variance s)) := by
    simp only [C,map_sum]
    simpa [variance] using tendsto_finsetSum s (fun i hi =>
      tendsto_finsetSum s (fun j _ => centered_mean A i j))
  have eq : (fun q => (count s q-meanSize s)^2)=C := by
    funext q
    rw [count,meanSize,←sum_sub_distrib,pow_two,sum_mul_sum]
    simp only [C,Finset.sum_apply,centeredPair,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,
      Pi.one_apply,smul_eq_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simpa only [eq] using lim

theorem variance_le (s : Finset Nat.Primes) : variance s ≤ meanSize s :=
  sum_le_sum fun _ _ => sub_le_self _ (sq_nonneg _)

/-- A finite collection of arbitrarily large test primes can have arbitrarily
large total progression density. -/
theorem large_test_family (N : ℕ) (M : ℝ) :
    ∃ s : Finset Nat.Primes, (∀ i∈s, N < i.val) ∧ M<meanSize s := by
  let small := (range (N+1)).subtype Nat.Prime
  let u (i : Nat.Primes) : ℝ := 1/i.val
  have hnon (i : Nat.Primes) : 0≤u i := by dsimp [u]; positivity
  have hsmall (i : Nat.Primes) : i∈small ↔ i.val≤N := by
    exact Finset.mem_subtype.trans (mem_range.trans Nat.lt_succ_iff)
  obtain ⟨t,ht⟩ : ∃ t : Finset Nat.Primes, M+∑ i∈small, u i < ∑ i∈t, u i := by
    by_contra! H
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le hnon H)
  let s := t.filter (fun i => N < i.val)
  have hs (i : Nat.Primes) (hi : i∈s) := (mem_filter.mp hi).2
  refine ⟨s,hs,?_⟩
  have low : (∑ i ∈ t.filter (fun i => ¬ N < i.val), u i) ≤ ∑ i∈small, u i :=
    sum_le_sum_of_subset_of_nonneg (fun i hi => (hsmall i).mpr (le_of_not_gt (mem_filter.mp hi).2))
      (fun i _ _ => hnon i)
  have part := sum_filter_add_sum_filter_not t (fun i : Nat.Primes => N < i.val) u
  have large : M<∑ i∈s, u i := by dsimp [s]; linarith only [low,part,ht]
  apply large.trans_le
  refine sum_le_sum fun i _ => ?_
  have hpos : (0:ℝ) < i.val.totient := by exact_mod_cast Nat.totient_pos.mpr i.property.pos
  simpa only [u,weight,one_div] using one_div_le_one_div_of_le hpos
    (show (i.val.totient:ℝ) ≤ i.val by exact_mod_cast Nat.totient_le i.val)

#print axioms large_test_family

#print axioms progression_mean
#print axioms count_variance
#print axioms variance_le

end
end CunninghamChain.JonesSmoothOrders
