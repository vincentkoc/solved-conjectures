import PoissonPlaneDegreeDescent
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! One prime divides every factor multiplicity of a nonlinear leading polynomial. -/

set_option pp.fullNames true

open Polynomial
namespace Arxiv.«math.0608009».LeadingCoordinates

variable {K : Type*} [Field K] [CharZero K]

theorem reduced_mate {F G : K[X][X]} (h : jacobian F G = 1)
    (hf : 1 < F.natDegree) :
    ∃ P : K[X][X], jacobian F P = 1 ∧ ¬ F.natDegree ∣ P.natDegree := by
  suffices step : ∀ n (Q : K[X][X]), Q.natDegree = n → jacobian F Q = 1 →
      ∃ P : K[X][X], jacobian F P = 1 ∧ ¬ F.natDegree ∣ P.natDegree by
    exact step _ G rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q hq one
    by_cases dvd : F.natDegree ∣ Q.natDegree
    · obtain ⟨c,k,lt,one'⟩ := reduce_once F Q one (by omega) (positive_mate_degree one hf) dvd
      exact ih _ (lt.trans_le hq.le) _ rfl one'
    · exact ⟨Q,one,dvd⟩

theorem shared_prime {d j : ℕ} (hd : 0 < d) (nd : ¬ d ∣ j) :
    ∃ q, q.Prime ∧ q ∣ d ∧ ∀ x y : ℕ, d*x = j*y → q ∣ y := by
  let g := Nat.gcd d j
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have rd : d / g * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have rj : j / g * g = j := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have cop : (d/g).Coprime (j/g) := Nat.coprime_div_gcd_div_gcd hg
  have ne : d/g ≠ 1 := by
    intro eq
    rw [eq,one_mul] at rd
    exact nd (rd ▸ Nat.gcd_dvd_right d j)
  obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd ne
  refine ⟨q,qp,qd.trans ⟨g,rd.symm⟩,?_⟩
  intro x y eq
  apply qd.trans
  apply cop.dvd_mul_left.mp
  refine ⟨x,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hg
  calc
    g * (j/g*y) = (j/g*g)*y := by ring
    _ = d*x := by rw [rj,eq]
    _ = (d/g*g)*x := by rw [rd]
    _ = g*(d/g*x) := by ring

theorem multiplicity_obstruction {F G : K[X][X]} (h : jacobian F G = 1)
    (hf : 1 < F.natDegree) :
    ∃ q, q.Prime ∧ q ∣ F.natDegree ∧
      ∀ p : K[X], Irreducible p → q ∣ multiplicity p F.leadingCoeff := by
  obtain ⟨P,one,nd⟩ := reduced_mate h hf
  have dp := positive_mate_degree one hf
  obtain ⟨D,hD⟩ := Nat.exists_eq_succ_of_ne_zero (show 0 < F.natDegree by omega).ne'
  obtain ⟨J,hJ⟩ := Nat.exists_eq_succ_of_ne_zero dp.ne'
  change F.natDegree = D+1 at hD
  change P.natDegree = J+1 at hJ
  have rel := leading_relation F P one hD hJ
  rw [←hD,←hJ] at rel
  have fa : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega))
  have pb : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt dp)
  obtain ⟨c,eq⟩ := leading_powers fa (by omega) dp rel
  have cn : c ≠ 0 := by rintro rfl; simpa [pb] using eq
  obtain ⟨q,qp,qd,property⟩ := shared_prime (by omega) nd
  refine ⟨q,qp,qd,?_⟩
  intro p hp
  have prime := hp.prime
  have a := FiniteMultiplicity.of_prime_left prime fa
  have b := FiniteMultiplicity.of_prime_left prime pb
  have prod := FiniteMultiplicity.of_prime_left prime (eq ▸ pow_ne_zero F.natDegree pb)
  have unit : IsUnit (C c) := (isUnit_iff_ne_zero.mpr cn).map C
  have v := congrArg (multiplicity p) eq
  rw [b.multiplicity_pow prime, multiplicity_mul prime prod,
    multiplicity_of_isUnit_right prime.not_isUnit unit, zero_add, a.multiplicity_pow prime] at v
  exact property _ _ v

#print axioms Arxiv.«math.0608009».LeadingCoordinates.reduced_mate
#print axioms Arxiv.«math.0608009».LeadingCoordinates.shared_prime
#print axioms Arxiv.«math.0608009».LeadingCoordinates.multiplicity_obstruction

end Arxiv.«math.0608009».LeadingCoordinates
