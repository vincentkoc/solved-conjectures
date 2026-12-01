import SolitaryEulerClearing
import FormalConjectures.Wikipedia.SolitaryNumber

/-! The Euler factors and the paired denominators of the divisor sum. -/
open Nat Finset
open scoped ArithmeticFunction.sigma
namespace SolitaryNumber.ClubHeight

def powerEvent (n p : ℕ) := p^(n.factorization p+1)
def localSum (n p : ℕ) := ∑ i ∈ range (n.factorization p+1), p^i

theorem event_geometry (n p : ℕ) (hp : p ∈ n.primeFactors) :
    powerEvent n p-1=(p-1)*localSum n p := by
  rw [mul_comm]
  exact (geom_sum_mul_of_one_le (Nat.prime_of_mem_primeFactors hp).one_le _).symm

theorem event_gt (n p : ℕ) (hp : p ∈ n.primeFactors) : p < powerEvent n p := by
  have pos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (n.support_factorization.symm ▸ hp))
  unfold powerEvent
  simpa only [pow_one] using Nat.pow_lt_pow_right (Nat.prime_of_mem_primeFactors hp).one_lt
    (show 1 < n.factorization p+1 by omega)

theorem event_inj (n : ℕ) : Set.InjOn (powerEvent n) n.primeFactors := by
  intro p hp u hu eq
  have hp' := Nat.prime_of_mem_primeFactors hp
  have h : p ∣ powerEvent n u := eq ▸ dvd_pow_self p (Nat.succ_ne_zero _)
  exact (Nat.prime_dvd_prime_iff_eq hp' (Nat.prime_of_mem_primeFactors hu)).mp
    (hp'.dvd_of_dvd_pow h)

theorem disjoint_events (n : ℕ) : Disjoint n.primeFactors (n.primeFactors.image (powerEvent n)) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
  have prime := Nat.prime_of_mem_primeFactors hp
  have eq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hu) prime).mp
    (dvd_pow_self u (Nat.succ_ne_zero _))
  exact (event_gt n u hu).ne eq

theorem odd_factors {n : ℕ} (ho : Odd n) (p : ℕ) (hp : p ∈ n.primeFactors) : Odd p := by
  obtain ⟨k,hk⟩ := Nat.dvd_of_mem_primeFactors hp
  rw [hk,Nat.odd_mul] at ho
  exact ho.1

theorem local_sum_odd {n : ℕ} (ho : Odd n) (sq : IsSquare n) (p : ℕ) (hp : p ∈ n.primeFactors) :
    Odd (localSum n p) := by
  have pn := odd_factors ho p hp
  have expo : Even (n.factorization p) := by
    obtain ⟨u,hu⟩ := sq
    have nz : u ≠ 0 := by intro eq; simp [eq] at hu; subst n; simp at ho
    rw [hu,Nat.factorization_mul nz nz,Finsupp.add_apply]
    exact ⟨_,rfl⟩
  rw [localSum,odd_sum_iff_odd_card_odd]
  simpa [pn.pow,Nat.odd_add_one] using expo

theorem event_product {n : ℕ} (hn : n ≠ 0) :
    (∏ v ∈ n.primeFactors ∪ n.primeFactors.image (powerEvent n), v)=
      n*(∏ p ∈ n.primeFactors,p)^2 := by
  rw [prod_union (disjoint_events n),prod_image (event_inj n)]
  simp only [powerEvent,pow_succ]
  rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn]
  ring

theorem event_card (n : ℕ) :
    (n.primeFactors ∪ n.primeFactors.image (powerEvent n)).card=2*n.primeFactors.card := by
  rw [card_union_of_disjoint (disjoint_events n),Finset.card_image_of_injOn (event_inj n)]
  omega

#print axioms SolitaryNumber.ClubHeight.event_geometry
#print axioms SolitaryNumber.ClubHeight.event_gt
#print axioms SolitaryNumber.ClubHeight.event_inj
#print axioms SolitaryNumber.ClubHeight.event_product
#print axioms SolitaryNumber.ClubHeight.local_sum_odd
#print axioms SolitaryNumber.ClubHeight.event_card
end SolitaryNumber.ClubHeight
