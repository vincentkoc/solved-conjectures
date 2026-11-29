import CunninghamJonesPrimeRadicals
import CunninghamJonesOrderMoments

/-! The exact mean of the finite radical splitting count bounds failures of common order divisibility. -/
namespace CunninghamChain.JonesSmoothOrders
open Polynomial Finset Filter Topology Erdos478.SplittingDensity Erdos478.RootMoments
open scoped Classical
noncomputable section

def common (a : Finset Nat.Primes) (i : Nat.Primes) (q : ℕ) : Prop :=
  i.val ∣ q-1 ∧ ∀ p∈a, i.val ∣ orderOf (p.val : ZMod q)

def splittingCount (a s : Finset Nat.Primes) : ℕ → ℝ :=
  ∑ i∈s, ∑ p∈a, indicator (radical p i)
def splittingMass (a s : Finset Nat.Primes) : ℝ :=
  ∑ i∈s, ∑ p∈a, (Module.finrank ℚ (SplitField (radical p i)):ℝ)⁻¹

theorem splitting_mean (A : PrimeAverage) (a s : Finset Nat.Primes) :
    Tendsto (fun X => A.avg X (splittingCount a s)) atTop (𝓝 (splittingMass a s)) := by
  simp only [splittingCount,splittingMass,map_sum]
  refine tendsto_finsetSum s fun i _ => tendsto_finsetSum a fun p _ => ?_
  apply split_mean A
  · exact monic_X_pow_sub_C _ i.property.ne_zero
  · simpa only [radical,natDegree_X_pow_sub_C] using i.property.pos
  · exact (prime_radical_irreducible p.property i.property).separable

theorem mass_le (a s : Finset Nat.Primes) {T : ℕ} (hT : 0<T) (hs : ∀ i∈s, T ≤ i.val) :
    splittingMass a s≤((a.card:ℝ)/T)*meanSize s := by
  unfold splittingMass meanSize
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  calc
    _ ≤ ∑ _p ∈ a, (T:ℝ)⁻¹*weight i := by
      apply sum_le_sum
      intro p _
      have hd := Nat.le_of_dvd (Module.finrank_pos (R:=ℚ) (M:=SplitField (radical p i)))
        (radical_field_degree p.property i.property)
      have bound : T*i.val.totient≤Module.finrank ℚ (SplitField (radical p i)) := by
        rw [Nat.totient_prime i.property]
        exact (Nat.mul_le_mul_right _ (hs i hi)).trans hd
      have hp : 0<(T:ℝ)*(i.val.totient:ℝ) := by exact_mod_cast Nat.mul_pos hT (Nat.totient_pos.mpr i.property.pos)
      have realBound : (T:ℝ)*(i.val.totient:ℝ)≤(Module.finrank ℚ (SplitField (radical p i)):ℝ) := by exact_mod_cast bound
      simpa [weight,mul_comm] using inv_anti₀ hp realBound
    _ = _ := by simp [div_eq_mul_inv,mul_assoc]

private theorem split_nonneg (p i : Nat.Primes) (q : ℕ) : 0 ≤ indicator (radical p i) q := by
  simp only [indicator]; split_ifs <;> norm_num

theorem splittingCount_nonneg (a s : Finset Nat.Primes) (q : ℕ) : 0≤splittingCount a s q := by
  simp only [splittingCount,Finset.sum_apply]
  exact sum_nonneg fun i _ => sum_nonneg fun p _ => split_nonneg p i q

/-- Each progression hit with a failed order condition contributes at least
one split radical. The same bad prime may occur for several generators. -/
theorem count_le_common_add_splits (a s : Finset Nat.Primes) {q : ℕ} (hq : q.Prime) :
    count s q≤((s.filter (fun i => common a i q)).card:ℝ)+splittingCount a s q := by
  simp only [count,splittingCount,Finset.sum_apply,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have nn := sum_nonneg (s:=a) (fun p _ => split_nonneg p i q)
  by_cases hd : i.val ∣ q-1
  · by_cases all : ∀ p∈a, i.val ∣ orderOf (p.val : ZMod q)
    · have good : common a i q := ⟨hd,all⟩
      rw [if_pos good]
      simpa [progression,event,hd] using nn
    · obtain ⟨p,hp,hbad⟩ : ∃ p∈a, ¬ i.val ∣ orderOf (p.val : ZMod q) := by simpa using all
      have split := radical_splits_of_order hq i.property hd hbad
      have single := single_le_sum (f:=fun x : Nat.Primes => indicator (radical x i) q)
        (fun x _ => split_nonneg x i q) hp
      have one : indicator (radical p i) q=1 := if_pos split
      rw [one] at single
      simpa [progression,event,common,hd,all] using single
  · simpa [progression,event,common,hd] using nn

#print axioms splitting_mean
#print axioms mass_le
#print axioms count_le_common_add_splits

end
end CunninghamChain.JonesSmoothOrders
