import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-! Unit roots of the cubic or the third cyclotomic factor away from three. -/
namespace Arxiv.«2211.10788».QuinticIndex

private theorem prime_unit {p : ℕ} (pp : p.Prime) {x : ℤ} (nz : (x:ZMod p)≠0) :
    IsCoprime (p:ℤ) x := by
  let : Fact p.Prime := ⟨pp⟩
  exact (ZMod.coe_int_isUnit_iff_isCoprime ..).mp (isUnit_iff_ne_zero.mpr nz)

private theorem lift_coprime {p e : ℕ} {x : ℤ} (cp : IsCoprime (p:ℤ) x) :
    IsCoprime ((p^e:ℕ):ℤ) x := by simpa only [Nat.cast_pow] using cp.pow_left (m:=e)

/-- At primes 2 modulo 3, cubing permutes the units at every positive power. -/
theorem inert_cube {p : ℕ} (pp : p.Prime) (inert : p%3=2) {a : ℤ}
    (unit : IsCoprime a (p:ℤ)) (e : ℕ) :
    ∃ x : ℤ, IsCoprime x ((p^(e+1):ℕ):ℤ) ∧ ((p^(e+1):ℕ):ℤ)∣x^3+a := by
  let M := p^(e+1)
  let : NeZero M := ⟨pow_ne_zero _ pp.ne_zero⟩
  have hp : ¬3∣p := by omega
  have hq : ¬3∣p-1 := by have := pp.two_le;omega
  have c : (Nat.card (ZMod M)ˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ pp]
    exact (((Nat.prime_three.coprime_iff_not_dvd.mpr hp).pow_right e).mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr hq)).symm
  have ua : IsCoprime (-a) (M:ℤ) := (lift_coprime unit.symm).symm.neg_left
  obtain ⟨u,hu⟩ := Nat.Coprime.pow_left_bijective c |>.surjective (ZMod.unitOfIsCoprime (-a) ua)
  let x : ℤ := (u.val.val:ℕ)
  have hx : (x:ZMod M)=u.val := by simp [x]
  refine ⟨x,((ZMod.coe_int_isUnit_iff_isCoprime ..).mp (hx ▸ u.isUnit)).symm,?_⟩
  have cube := congrArg (fun v : (ZMod M)ˣ => v.val) hu
  change u.val^3=(-a:ℤ) at cube
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  push_cast
  rw [hx,cube]
  simp

/-- At primes 1 modulo 3, the unit group at every positive power contains
a primitive cube root whose third cyclotomic polynomial vanishes. -/
theorem split_cyclotomic {p : ℕ} (pp : p.Prime) (split : p%3=1) (e : ℕ) :
    ∃ x : ℤ, IsCoprime x ((p^(e+1):ℕ):ℤ) ∧ ((p^(e+1):ℕ):ℤ)∣x^2+x+1 := by
  let M := p^(e+1)
  let : NeZero M := ⟨pow_ne_zero _ pp.ne_zero⟩
  let : Fact p.Prime := ⟨pp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have dv : 3∣Fintype.card (ZMod M)ˣ := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ pp]
    exact dvd_mul_of_dvd_right (by have := pp.two_le;omega : 3∣p-1) _
  obtain ⟨u,ord⟩ := exists_prime_orderOf_dvd_card 3 dv
  let x : ℤ := (u.val.val:ℕ)
  have hx : (x:ZMod M)=u.val := by simp [x]
  have cube : u.val^3=1 := by
    exact congrArg (fun v : (ZMod M)ˣ => v.val) (ord ▸ pow_orderOf_eq_one u : u^3=1)
  have prod : (M:ℤ)∣(x-1)*(x^2+x+1) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast
    rw [hx]
    linear_combination cube
  refine ⟨x,((ZMod.coe_int_isUnit_iff_isCoprime ..).mp (hx ▸ u.isUnit)).symm,?_⟩
  by_cases one : (x:ZMod p)=1
  · have three : (3:ZMod p)≠0 := by
      have nd : ¬p∣3 := by
        intro d
        have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp d
        omega
      exact fun h => nd ((ZMod.natCast_eq_zero_iff ..).mp h)
    have uc : IsCoprime (p:ℤ) (x^2+x+1) := prime_unit pp (by push_cast;rw [one];norm_num;exact three)
    have dx := (lift_coprime (e:=e+1) uc).dvd_of_dvd_mul_right prod
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dx
    push_cast at eq
    have ue : u=1 := Units.ext (by rw [←hx];exact sub_eq_zero.mp eq)
    simp [ue] at ord
  · have uc : IsCoprime (p:ℤ) (x-1) := prime_unit pp (by push_cast;exact sub_ne_zero.mpr one)
    exact (lift_coprime (e:=e+1) uc).dvd_of_dvd_mul_left prod

#print axioms inert_cube
#print axioms split_cyclotomic
end Arxiv.«2211.10788».QuinticIndex
