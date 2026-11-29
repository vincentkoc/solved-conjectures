import HosoyaShiftedUnitCounts
import HosoyaRoughCofactorMass

/-! A lower bound uniform in the shift for the double unit sieve. -/
namespace Arxiv.«2211.10788».PrimeGcdAtoms
open Finset Filter Real IndexDivisors
noncomputable section

theorem sifted_totient (S : Finset ℕ) (c : ℕ) (pr : ∀ q∈S,q.Prime ∧ 3≤q) :
    (S.prod id).totient^3≤(S.prod id)^2*(sifted (S.prod id) c).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sifted]
  | @insert p S no ih =>
    have pp := (pr p (mem_insert_self ..)).1
    have big := (pr p (mem_insert_self ..)).2
    have prev (q) (hq : q∈S) := pr q (mem_insert_of_mem hq)
    have alive : 0<S.prod id := prod_pos fun q hq => (prev q hq).1.pos
    have co : p.Coprime (S.prod id) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes pp (prev q hq).1).mpr (fun eq => no (eq ▸ hq))
    have localBound : p.totient^3≤p^2*(sifted p c).card := by
      have tr := sifted_prime p c pp
      rw [Nat.totient_prime pp]
      obtain ⟨v,eq⟩ := Nat.exists_eq_add_of_le big
      rw [eq] at tr ⊢
      have one : 3+v-1=v+2 := by omega
      have two : 3+v-2=v+1 := by omega
      rw [one]
      rw [two] at tr
      exact le_trans (by nlinarith [sq_nonneg (v:ℤ)] : (v+2)^3≤(3+v)^2*(v+1))
        (Nat.mul_le_mul_left _ tr)
    rw [prod_insert no,id_eq,mul_pow,Nat.totient_mul co,mul_pow]
    calc
      _ ≤ (p^2*(sifted p c).card)*((S.prod id)^2*(sifted (S.prod id) c).card) :=
        Nat.mul_le_mul localBound (ih prev)
      _ = (p^2*(S.prod id)^2)*((sifted p c).card*(sifted (S.prod id) c).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (sifted_product pp.pos alive co c)

theorem rough_sifted_lower :
    ∀ᶠ Y : ℕ in atTop, ∀ A c : ℕ, 2∣A →
      (1/(2*exp 4*log Y))^3 ≤ ((sifted (roughProduct A Y) c).card:ℝ)/(roughProduct A Y) := by
  filter_upwards [rough_totient_log_lower,eventually_ge_atTop 2] with Y lower hy
  intro A c ev
  let P := roughProduct A Y
  have pp : 0<(P:ℝ) := by exact_mod_cast roughProduct_pos A Y
  have pr (q : ℕ) (h : q∈sievePrimes A Y) : q.Prime ∧ 3≤q := by
    obtain ⟨hq,nd⟩ := mem_filter.mp h
    have prime := (Nat.mem_primesLE.mp hq).2
    exact ⟨prime,by have := prime.two_le;by_contra! sm;exact nd ((show q=2 by omega) ▸ ev)⟩
  have bound : (P.totient:ℝ)^3≤(P:ℝ)^2*((sifted P c).card:ℝ) := by exact_mod_cast sifted_totient _ c pr
  have lp : 0<log (Y:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<Y))
  calc
    _ ≤ ((P.totient:ℝ)/P)^3 := pow_le_pow_left₀ (by positivity) (lower A) _
    _ ≤ _ := by
      rw [div_pow,div_le_div_iff₀ (pow_pos pp 3) pp]
      nlinarith [mul_le_mul_of_nonneg_right bound pp.le]

#print axioms sifted_totient
#print axioms rough_sifted_lower
end
end Arxiv.«2211.10788».PrimeGcdAtoms
