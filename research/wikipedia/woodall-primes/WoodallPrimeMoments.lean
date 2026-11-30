import WoodallProgressionDistribution

/-! # Single- and two-prime counts for the actual Woodall values -/

open Finset
namespace WoodallPrimes.ResidueDistribution

noncomputable def mark (p n : ℕ) : ℝ := if p ∣ woodall n then 1 else 0

theorem mark_sq (p n : ℕ) : (mark p n)^2=mark p n := by
  unfold mark
  split_ifs <;> norm_num

theorem mark_pair {p q : ℕ} (h : p.Coprime q) (n : ℕ) :
    mark p n * mark q n = mark (p*q) n := by
  unfold mark
  by_cases hp : p ∣ woodall n <;> by_cases hq : q ∣ woodall n
  · simp [hp,hq,h.mul_dvd_of_dvd_of_dvd hp hq]
  · have hn : ¬ p*q ∣ woodall n := fun z => hq ((dvd_mul_left q p).trans z)
    simp [hp,hq,hn]
  · have hn : ¬ p*q ∣ woodall n := fun z => hp ((dvd_mul_right p q).trans z)
    simp [hp,hq,hn]
  · have hn : ¬ p*q ∣ woodall n := fun z => hp ((dvd_mul_right p q).trans z)
    simp [hp,hq,hn]

theorem mark_error {m D : ℕ} [NeZero m] (hc : (2*D).Coprime m)
    {A : ℕ} (hA : 0 < A) (N : ℕ) :
    |(∑ i ∈ range N, mark m (D*i+A))-(N:ℝ)/m| ≤ m := by
  have he := progression_error (Nat.coprime_mul_iff_left.mp hc).2
    (Nat.coprime_mul_iff_left.mp hc).1 hA N ({0} : Finset (ZMod m))
  have hm : (progressionHits m D A N {0}:ℝ) = ∑ i ∈ range N, mark m (D*i+A) := by
    simp [progressionHits,ZMod.natCast_eq_zero_iff,mark]
  rw [hm] at he
  exact (by simpa only [card_singleton,Nat.cast_one,mul_one,one_mul] using he :
    |(∑ i ∈ range N, mark m (D*i+A))-(N:ℝ)/m| ≤ m.totient).trans
    (by exact_mod_cast Nat.totient_le m)

theorem pair_mark_error {p q D : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hc : (2*D).Coprime p) (hd : (2*D).Coprime q) {A : ℕ} (hA : 0 < A) (N : ℕ) :
    |(∑ i ∈ range N, mark p (D*i+A)*mark q (D*i+A))-(N:ℝ)*((1/(p:ℝ))*(1/(q:ℝ)))| ≤ (p:ℝ)*q := by
  have : NeZero (p*q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have he := mark_error (hc.mul_right hd) hA N
  simp_rw [mark_pair ((Nat.coprime_primes hp hq).mpr hne)]
  push_cast at he
  simpa only [div_eq_mul_inv,mul_inv_rev,one_mul,mul_comm (q:ℝ)⁻¹] using he

end WoodallPrimes.ResidueDistribution

#print axioms WoodallPrimes.ResidueDistribution.mark_sq
#print axioms WoodallPrimes.ResidueDistribution.mark_pair
#print axioms WoodallPrimes.ResidueDistribution.mark_error
#print axioms WoodallPrimes.ResidueDistribution.pair_mark_error
