import BunyakovskyCutoffLevels
import BunyakovskyAlmostPrimeValues
import BunyakovskySmallPrimeProgression

/-! # Almost-prime polynomial values on a dyadic interval -/

open Finset Polynomial CunninghamChain.BrunBlocks
namespace Bunyakovsky.AlmostPrimeValues

/-- Certificate on an original input in (X,2X]. The prime-factor bound uses
multiplicity and the roughness threshold uses the whole interval endpoint. -/
noncomputable def goodInputs (f : ℤ[X]) (B L X : ℕ) : Finset ℕ := by
  classical
  exact (Ioc X (2*X)).filter fun n ↦
    let y := (f.eval (n:ℤ)).natAbs
    Nat.IsAtMostAlmostPrime (L*f.natDegree+1) y ∧
      ∀ p : ℕ, p.Prime → p ∣ y → B < p ∧ 2*X < p^L

theorem certify_input {f : ℤ[X]} {B L X n Z : ℕ} (hZ : 1 < Z) (hL : 0 < L)
    (hB : B ≤ Z) (height : (∑ i ∈ f.support,(f.coeff i).natAbs) ≤ Z)
    (interval : X < n ∧ n ≤ 2*X) (scale : 2*X ≤ Z^L)
    (rough : ∀ p : ℕ, p.Prime → p ≤ Z → ¬(p:ℤ) ∣ f.eval (n:ℤ)) :
    n ∈ goodInputs f B L X := by
  classical
  let y := (f.eval (n:ℤ)).natAbs
  have hr (p : ℕ) (hp : p.Prime) (hd : p ∣ y) : Z < p := by
    by_contra! le
    exact rough p hp le (Int.natCast_dvd.mpr hd)
  have nonzero : y ≠ 0 := by
    intro h
    have := hr 2 Nat.prime_two (h ▸ dvd_zero _)
    omega
  have size : y ≤ Z^(L*f.natDegree+1) := by
    calc
      y ≤ _ := evaluation_bound f n (by omega)
      _ ≤ Z*(Z^L)^f.natDegree := Nat.mul_le_mul height (Nat.pow_le_pow_left (interval.2.trans scale) _)
      _ = _ := by rw [pow_succ Z (L*f.natDegree),pow_mul,mul_comm]
  apply mem_filter.mpr
  refine ⟨mem_Ioc.mpr interval,rough_factor_count hZ nonzero size hr,?_⟩
  intro p hp hd
  exact ⟨hB.trans_lt (hr p hp hd),scale.trans_lt (Nat.pow_lt_pow_left (hr p hp hd) hL.ne')⟩

end Bunyakovsky.AlmostPrimeValues

#print axioms Bunyakovsky.AlmostPrimeValues.certify_input
