import FormalConjectures.Wikipedia.SternPrime

/-! # Forbidden quadratic residues in the Stern representation problem -/

open Finset
namespace SternPrime.QuadraticSieve

noncomputable def roots (q ℓ : ℕ) : Finset (ZMod ℓ) :=
  if h : ℓ.Prime then
    letI : Fact ℓ.Prime := ⟨h⟩
    univ.filter fun x => 72*x^2=(q:ZMod ℓ)
  else ∅

theorem root_iff (q : ℕ) {ℓ : ℕ} (hℓ : ℓ.Prime) (x : ZMod ℓ) :
    x ∈ roots q ℓ ↔ 72*x^2=(q:ZMod ℓ) := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  simp [roots,hℓ]

theorem at_most_two (q : ℕ) {ℓ : ℕ} (hp : ℓ.Prime) (hl : 3<ℓ) :
    (roots q ℓ).card ≤ 2 := by
  classical
  have : Fact ℓ.Prime := ⟨hp⟩
  have coeff : (72:ZMod ℓ)≠0 := by
    intro h
    have d : ℓ ∣ 72 := (ZMod.natCast_eq_zero_iff 72 ℓ).mp h
    have fact : (72:ℕ)=2^3*3^2 := by decide
    rw [fact] at d
    rcases hp.dvd_mul.mp d with d|d
    · have := Nat.le_of_dvd (by decide : 0<2) (hp.dvd_of_dvd_pow d); omega
    · have := Nat.le_of_dvd (by decide : 0<3) (hp.dvd_of_dvd_pow d); omega
  by_cases h : (roots q ℓ).Nonempty
  · obtain ⟨r,hr⟩ := h
    have sub : roots q ℓ ⊆ {r,-r} := by
      intro x hx
      have eq := ((root_iff _ hp _).mp hx).trans ((root_iff _ hp _).mp hr).symm
      have pair := sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ coeff eq)
      simpa using pair
    exact (card_le_card sub).trans (card_le_two)
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem subtract_hit {q t ℓ : ℕ} (hp : ℓ.Prime) (hle : 72*t^2≤q) :
    ℓ ∣ q-2*(6*t)^2 ↔ (t:ZMod ℓ) ∈ roots q ℓ := by
  rw [root_iff _ hp]
  have eq : 2*(6*t)^2=72*t^2 := by ring
  rw [eq,← ZMod.natCast_eq_zero_iff,Nat.cast_sub hle]
  push_cast
  exact sub_eq_zero.trans eq_comm

theorem original_remainder {q t : ℕ} (ht : 0<t) (hle : 72*t^2≤q)
    (hp : (q-72*t^2).Prime) : HasPrimePlusTwiceSquare q := by
  refine ⟨_,6*t,hp,by omega,?_⟩
  rw [show 2*(6*t)^2=72*t^2 by ring,Nat.sub_add_cancel hle]

end SternPrime.QuadraticSieve

#print axioms SternPrime.QuadraticSieve.root_iff
#print axioms SternPrime.QuadraticSieve.at_most_two
#print axioms SternPrime.QuadraticSieve.subtract_hit
#print axioms SternPrime.QuadraticSieve.original_remainder
