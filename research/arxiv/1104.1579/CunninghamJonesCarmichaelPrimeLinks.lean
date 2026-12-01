import CunninghamJonesPrimeCofactorReturn
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael

/-! Recover one prime in the cofactor from a prime-power divisor of its group exponent. -/

namespace CunninghamChain.CyclicJones
open ArithmeticFunction Finset

private theorem exponent_pos {M : ℕ} (mp : 0<M) : 0<carmichael M :=
  Nat.pos_of_dvd_of_pos (carmichael_dvd_totient M) (Nat.totient_pos.mpr mp)

private theorem carmichael_return {x M : ℕ} (cop : x.Coprime M) : x^(carmichael M) ≡ 1 [MOD M] := by
  have eq := congrArg (fun u : (ZMod M)ˣ => (u:ZMod M)) (pow_carmichael (ZMod.unitOfCoprime x cop))
  exact (ZMod.natCast_eq_natCast_iff ..).mp (by simpa only [Nat.cast_pow,Nat.cast_one,Units.val_pow_eq_pow_val,Units.val_one,ZMod.coe_unitOfCoprime] using eq)

private theorem prime_power_lcm_witness {q b : ℕ} (hp : q.Prime) (bp : 0<b) (f : ℕ → ℕ)
    (S : Finset ℕ) (pos : ∀ p∈S,0<f p) (div : q^b∣S.lcm f) : ∃ p∈S,q^b∣f p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [lcm_empty] at div
    exact False.elim ((Nat.one_lt_pow bp.ne' hp.one_lt).not_ge (Nat.le_of_dvd (by decide) div))
  | @insert i s h ih =>
    have ip := pos i (mem_insert_self ..)
    have sp (p) (v : p∈s) := pos p (mem_insert_of_mem v)
    rw [lcm_insert] at div
    change q^b∣(f i).lcm (s.lcm f) at div
    have lp := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (fun p h => (sp p h).ne'))
    rcases period_prime_power hp ip lp div with left|right
    · exact ⟨i,mem_insert_self ..,left⟩
    · obtain ⟨p,v,z⟩ := ih sp right
      exact ⟨p,mem_insert_of_mem v,z⟩

/-- A q-power in the Carmichael exponent is supplied by a single prime minus
one, whenever q itself is absent from the modulus. -/
theorem prime_link_of_exponent {M q b : ℕ} (mp : 0<M) (hp : q.Prime) (cop : M.Coprime q)
    (bp : 0<b) (div : q^b∣carmichael M) : ∃ l∈M.primeFactors,q^b∣l-1 := by
  let : NeZero M := ⟨mp.ne'⟩
  rw [carmichael_factorization M] at div
  obtain ⟨l,mem,hit⟩ := prime_power_lcm_witness hp bp _ _ (fun p h =>
    exponent_pos (pow_pos (Nat.prime_of_mem_primeFactors h).pos _)) div
  have lp := Nat.prime_of_mem_primeFactors mem
  have distinct : q≠l := fun eq => (hp.coprime_iff_not_dvd.mp cop.symm) (eq ▸ Nat.dvd_of_mem_primeFactors mem)
  have lv : 0<M.factorization l := Finsupp.mem_support_iff.mp mem |> Nat.pos_of_ne_zero
  have dv := hit.trans (carmichael_dvd_totient (l^M.factorization l))
  rw [Nat.totient_prime_pow lp lv] at dv
  exact ⟨l,mem,(((Nat.coprime_primes hp lp).mpr distinct).pow_left b |>.pow_right _).dvd_mul_left.mp dv⟩

/-- In any surviving degree, q-adic depth beyond the Fermat heights and the
absolute period bound forces a single cofactor prime congruent to 1 modulo
the full remaining power of q. -/
theorem cofactor_prime_link {j q a M : ℕ} [Fact q.Prime]
    (odd : Odd q) (hj : 0<j) (cls : 30∣j+1) (deg : j+1=M*q^a) (cop : M.Coprime q)
    (c₁ : Nat.Coprime 11 (j+1)) (c₂ : Nat.Coprime 31 (j+1))
    (red : ¬Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ))) :
    a≤fermatHeight q+Nat.log q 402 ∨
      ∃ l∈M.primeFactors, q^(a-fermatHeight q-Nat.log q 402)∣l-1 := by
  have hp : q.Prime := Fact.out
  have mp : 0<M := Nat.pos_of_ne_zero (fun h => by simp [h] at deg)
  have md : M∣j+1 := deg ▸ dvd_mul_right ..
  have pos := exponent_pos mp
  have cap := cofactor_return_bound odd hj cls deg cop c₁ c₂ pos
    (carmichael_return (c₁.of_dvd_right md)) (carmichael_return (c₂.of_dvd_right md)) red
  have logcap := Nat.le_log_of_pow_le hp.one_lt cap
  by_cases small : a≤fermatHeight q+Nat.log q 402
  · exact Or.inl small
  · exact Or.inr (prime_link_of_exponent mp hp cop (by omega) ((padicValNat_dvd_iff_le pos.ne').mpr (by omega)))

#print axioms prime_link_of_exponent
#print axioms cofactor_prime_link

end CunninghamChain.CyclicJones
