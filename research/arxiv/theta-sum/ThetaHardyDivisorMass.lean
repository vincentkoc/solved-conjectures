import ThetaHardyOrbitDisplacement

/-! Exact divisor scaling bounds the total absolute weight attached to any prescribed set of primes. -/
noncomputable section
open Real Finset
namespace Arxiv.«2501.03234».ThetaHardyDivisorMass
open ThetaHardyFlipTerms ThetaHardyPowerPeriods ThetaHardyPowerTail ThetaSignedExtremeSpectrum

def mass (d : ℝ) (z : ℕ×ℕ) := weight z^(1+d)
lemma positive (d : ℝ) (z : ℕ×ℕ) : 0≤ mass d z := rpow_nonneg (weight_nonneg _) _

lemma divisor {n : ℕ} (hn : 0<n) {d : ℝ} (hd : 0<d) (R : Finset (ℕ×ℕ))
    (divides : ∀ z∈R,n∣z.2) : ∑ z∈R,mass d z≤ scale n d*∑' z,mass d z := by
  classical
  let f (z : ℕ×ℕ) := if n∣z.2 then mass d z else 0
  have pos (z : ℕ×ℕ) : 0≤f z := by dsimp [f]; split <;> simp [positive]
  have comp (z : ℕ×ℕ) : ‖f z‖≤ mass d z := by
    rw [Real.norm_eq_abs,abs_of_nonneg (pos _)]
    dsimp [f];split <;> simp [positive]
  have sumF : Summable f := (summable_weights hd).of_norm_bounded comp
  have inj : Function.Injective (stretch n) := by
    rintro ⟨u,b⟩ ⟨v,c⟩ h
    have hu := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    exact Prod.ext hu (Nat.eq_of_mul_eq_mul_left hn hb)
  have res : ∑' z,f z=∑' z,f (stretch n z) := by
    symm
    apply inj.tsum_eq
    rintro ⟨u,b⟩ h
    by_cases nb : n∣b
    · obtain ⟨c,rfl⟩ := nb
      exact ⟨(u,c),rfl⟩
    · exact False.elim (h (by simp [f,nb]))
  have eq (z : ℕ×ℕ) : f (stretch n z)=scale n d*mass d z := by
    simp only [f,stretch,Nat.dvd_mul_right,if_true]
    exact factor n d z
  calc
    ∑ z∈R,mass d z = ∑ z∈R,f z := sum_congr rfl (fun z hz => by simp [f,divides z hz])
    _ ≤ ∑' z,f z := sumF.sum_le_tsum R (fun z _ => pos z)
    _ = _ := by rw [res];simp_rw [eq];rw [tsum_mul_left]

theorem prescribed (D : Finset ℕ) (primes : ∀ p∈D,p.Prime) {d : ℝ} (hd : 0<d)
    (R : Finset (ℕ×ℕ)) (all_dvd : ∀ z∈R,∀ p∈D,p∣z.2) :
    ∑ z∈R,mass d z≤(∏ p∈D,scale p d)*∑' z,mass d z := by
  have hn : 0<∏ p∈D,p := Finset.prod_pos (fun p h => (primes p h).pos)
  have divides (z : ℕ×ℕ) (hz : z∈R) : (∏ p∈D,p)∣z.2 := by
    by_cases h : z.2=0
    · simp [h]
    have sub : D⊆z.2.primeFactors := fun p hmem => Nat.mem_primeFactors.mpr ⟨primes p hmem,all_dvd z hz p hmem,h⟩
    exact (prod_dvd_prod_of_subset D z.2.primeFactors (fun p => p) sub).trans (Nat.prod_primeFactors_dvd _)
  have scale_prod (A : Finset ℕ) : scale (∏ p∈A,p) d=∏ p∈A,scale p d := by
    induction A using Finset.induction_on with
    | empty => simp [scale]
    | @insert p A hp ih =>
      rw [prod_insert hp,prod_insert hp,←ih]
      simp [scale,Nat.cast_mul,one_div,mul_inv_rev,mul_comm]
      exact Real.mul_rpow (by positivity) (by positivity)
  simpa only [scale_prod] using divisor hn hd R divides

#print axioms prescribed
end Arxiv.«2501.03234».ThetaHardyDivisorMass
