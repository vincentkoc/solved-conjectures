import HosoyaQuinticPrimeRoots
import HosoyaQuinticThreeAdic
import HosoyaQuinticUnitGroups

/-! Exact unit-intersectivity criterion for the cubic times cyclotomic quintic. -/
namespace Arxiv.«2211.10788».QuinticIndex

def Admissible (a : ℤ) : Prop :=
  (a ≡ 1 [ZMOD 9] ∨ a ≡ -1 [ZMOD 9]) ∧
    ∀ p : ℕ, p.Prime → (p:ℤ)∣a → p%3=1

private theorem constant_prime {a : ℤ} {p : ℕ} (pp : p.Prime) (ne : p≠3)
    (div : (p:ℤ)∣a) (root : UnitRoot a p) : p%3=1 := by
  let : Fact p.Prime := ⟨pp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨x,unit,hit⟩ := root
  let u := ZMod.unitOfIsCoprime x unit
  have ux : (u:ZMod p)=(x:ZMod p) := rfl
  have nz : (x:ZMod p)≠0 := ux ▸ u.ne_zero
  have za := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr div
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hit
  unfold fibre at h
  push_cast at h
  rw [za,add_zero] at h
  have quadratic := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 nz)
  have cube : u^3=1 := by
    apply Units.ext
    change (x:ZMod p)^3=1
    linear_combination ((x:ZMod p)-1)*quadratic
  have nontrivial : u≠1 := by
    intro one
    have eq : (x:ZMod p)=1 := ux ▸ congrArg (fun v : (ZMod p)ˣ => v.val) one
    rw [eq] at quadratic
    have three : (3:ZMod p)=0 := by linear_combination quadratic
    exact ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff ..).mp three))
  have ord : orderOf u=3 := orderOf_eq_prime cube nontrivial
  have dvd := orderOf_dvd_card (x:=u)
  rw [ord,ZMod.card_units_eq_totient,Nat.totient_prime pp] at dvd
  have := pp.two_le
  omega

/-- The quintic has roots at arbitrarily large prime arguments modulo
every positive integer exactly for these signed cubic constants. -/
theorem prime_roots_iff (a : ℤ) : PrimeRoots a ↔ Admissible a := by
  rw [prime_roots_iff_unit_powers]
  constructor
  · intro roots
    obtain ⟨x,xu,xh⟩ := roots 3 Nat.prime_three 2
    have ux : ¬(3:ℤ)∣x := by
      intro dv
      have h := IsCoprime.isUnit_of_dvd' xu dv (by decide : (3:ℤ)∣((3^(2+1):ℕ):ℤ))
      exact (by decide : ¬IsUnit (3:ℤ)) h
    have base := three_necessary ux xh
    refine ⟨base,?_⟩
    intro p pp div
    have ne : p≠3 := by
      rintro rfl
      rcases base with h|h <;> rw [Int.modEq_iff_dvd] at h <;> omega
    exact constant_prime pp ne div (by simpa using roots p pp 0)
  · rintro ⟨base,primes⟩ p pp e
    by_cases three : p=3
    · subst p
      obtain ⟨x,nz,dv⟩ := three_power_cube base (e+1)
      have cp : IsCoprime x (3:ℤ) := by
        apply Int.isCoprime_iff_gcd_eq_one.mpr
        change x.natAbs.Coprime 3
        exact (Nat.prime_three.coprime_iff_not_dvd.mpr
          (fun h => nz (Int.natAbs_dvd_natAbs.mp (by simpa using h)))).symm
      exact ⟨x,by simpa only [Nat.cast_pow,Nat.cast_ofNat,fibre] using cp.pow_right (n:=e+1),
        by simpa only [Nat.cast_pow,Nat.cast_ofNat,fibre] using dvd_mul_of_dvd_left dv (x^2+x+1)⟩
    · by_cases split : p%3=1
      · obtain ⟨x,xu,hit⟩ := split_cyclotomic pp split e
        exact ⟨x,xu,dvd_mul_of_dvd_right hit (x^3+a)⟩
      · have hp : ¬3∣p := fun h => three ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h).symm
        have cp : IsCoprime a (p:ℤ) := by
          apply Int.isCoprime_iff_gcd_eq_one.mpr
          change a.natAbs.Coprime p
          exact (pp.coprime_iff_not_dvd.mpr (fun h =>
            split (primes p pp (Int.natAbs_dvd_natAbs.mp (by simpa using h))))).symm
        obtain ⟨x,unit,hit⟩ := inert_cube pp (by omega) cp e
        exact ⟨x,unit,dvd_mul_of_dvd_left hit (x^2+x+1)⟩

#print axioms prime_roots_iff
end Arxiv.«2211.10788».QuinticIndex
