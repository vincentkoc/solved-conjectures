import CunninghamPrimeProgressionBand

/-! Large powers of the finitely many small primes in a residual index
have uniformly negligible reciprocal mass in the square band. -/
namespace CunninghamChain.SeriesDeficit
open Finset Filter Real
open scoped Classical
noncomputable section

private theorem cover_mass (Q K : Finset ℕ) (T : ℕ → ℕ → Prop)
    [∀ q, DecidablePred (T q)] (cover : ∀ p∈Q,∃ q∈K,T q p) :
    (∑ p∈Q,(p:ℝ)⁻¹) ≤ ∑ q∈K,∑ p∈Q.filter (T q),(p:ℝ)⁻¹ := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨q,hq,hp⟩ := cover p hp
  have h := single_le_sum (f:=fun q => if T q p then (p:ℝ)⁻¹ else 0)
    (fun i _ => by split_ifs <;> positivity) hq
  simpa only [if_pos hp] using h

theorem small_power_mass (Y e : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ Q : Finset ℕ,
      (∀ p∈Q,p.Prime ∧ k<p ∧ p≤k^2 ∧ ∃ q∈Y.primesLE,q^(e+1)∣p-1) →
      (∑ p∈Q,(p:ℝ)⁻¹) ≤ (Y.primesLE.card:ℝ)*(2*exp 2)*((2:ℝ)^e)⁻¹ := by
  let K := Y.primesLE
  have each : ∀ q∈K,∀ᶠ k : ℕ in atTop, ∀ Q : Finset ℕ,
      (∀ p∈Q,p.Prime ∧ k<p ∧ p≤k^2 ∧ (p:ZMod (q^(e+1)))=1) →
      (∑ p∈Q,(p:ℝ)⁻¹) ≤ 2*exp 2*((q^(e+1)).totient:ℝ)⁻¹ :=
    fun q hq => progression_band_mass _ (pow_pos (Nat.prime_of_mem_primesLE hq).pos _)
  filter_upwards [(eventually_all_finset K).mpr each] with k bounds
  intro Q good
  have cover := cover_mass Q K (fun q p => q^(e+1)∣p-1) (fun p hp => (good p hp).2.2.2)
  refine cover.trans ?_
  have bound (q : ℕ) (hq : q∈K) : (∑ p∈Q.filter (fun p => q^(e+1)∣p-1),(p:ℝ)⁻¹) ≤
      2*exp 2*((2:ℝ)^e)⁻¹ := by
    have pr := Nat.prime_of_mem_primesLE hq
    have lo : 2^e≤(q^(e+1)).totient := by
      rw [Nat.totient_prime_pow_succ pr]
      exact (Nat.pow_le_pow_left pr.two_le e).trans (Nat.le_mul_of_pos_right _ (by have := pr.two_le;omega))
    refine (bounds q hq _ ?_).trans (mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity : 0<(2:ℝ)^e) (by exact_mod_cast lo)) (by positivity))
    intro p hp
    obtain ⟨mem,dv⟩ := mem_filter.mp hp
    obtain ⟨prime,low,high,_⟩ := good p mem
    refine ⟨prime,low,high,?_⟩
    have eq : p-1+1=p := Nat.sub_add_cancel prime.one_le
    have z := (ZMod.natCast_eq_zero_iff ..).mpr dv
    have cast := congrArg (fun i : ℕ => (i:ZMod (q^(e+1)))) eq
    simpa only [Nat.cast_add,Nat.cast_one,z,zero_add] using cast.symm
  simpa only [sum_const,nsmul_eq_mul,mul_assoc,K] using sum_le_sum bound

#print axioms small_power_mass
end
end CunninghamChain.SeriesDeficit
