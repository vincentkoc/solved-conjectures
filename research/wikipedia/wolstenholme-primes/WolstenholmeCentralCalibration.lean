import WolstenholmeProductSecants

/-! The central binomial coefficient calibrates every divided difference of the row. -/
namespace WolstenholmePrime.BinomialRows
open Finset

def shape (a : ℕ) : ℤ := (a:ℤ)*(a+1)

theorem central_secants (h p : ℕ) (hp : p=2*h+1) (a b : ℕ) :
    ∃ t : ℤ, 2*((p-1).factorial:ℤ)*((row p a:ℤ)-row p b) =
      (shape a-shape b)*(((p-1).factorial:ℤ)*((row p 1:ℤ)-1)+(p:ℤ)^4*t) := by
  let d (i : ℕ) : ℤ := ((i+1 : ℕ):ℤ)*((p-(i+1):ℕ):ℤ)
  have eval (x : ℕ) : ((p-1).factorial:ℤ)*(row p x:ℤ) =
      ∏ i ∈ range h, (d i+(p:ℤ)^2*shape x) := by
    have z := congrArg (fun k : ℕ => (k:ℤ)) (paired_product h x p hp)
    simpa only [d,shape,Nat.cast_mul,Nat.cast_add,Nat.cast_prod,Nat.cast_pow,Nat.cast_one] using z
  obtain ⟨c,R⟩ := product_secants d ((p:ℤ)^2) h
  have sec (a b : ℕ) : ∃ t : ℤ, ((p-1).factorial:ℤ)*((row p a:ℤ)-row p b) =
      (shape a-shape b)*((p:ℤ)^2*c+(p:ℤ)^4*t) := by
    obtain ⟨t,eq⟩ := R (shape a) (shape b)
    rw [← eval,← eval] at eq
    refine ⟨t,?_⟩
    linear_combination eq
  obtain ⟨t,u⟩ := sec a b
  obtain ⟨k,v⟩ := sec 1 0
  have zero : row p 0=1 := by simp [row]
  rw [zero] at v
  norm_num [shape] at v
  refine ⟨2*(t-k),?_⟩
  linear_combination 2*u-(shape a-shape b)*v

theorem prime_power_cancel {p x y : ℤ} (hp : Prime p) (unit : ¬p ∣ y) (k : ℕ) :
    p^k ∣ x*y ↔ p^k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    constructor
    · intro div
      have px : p ∣ x := (hp.dvd_mul.mp ((dvd_pow_self p (by omega : k+1≠0)).trans div)).resolve_right unit
      obtain ⟨z,rfl⟩ := px
      rw [pow_succ',mul_assoc,mul_dvd_mul_iff_left hp.ne_zero] at div
      rw [pow_succ',mul_dvd_mul_iff_left hp.ne_zero]
      exact (ih).mp div
    · exact fun h => dvd_mul_of_dvd_left h y

#print axioms WolstenholmePrime.BinomialRows.central_secants
#print axioms WolstenholmePrime.BinomialRows.prime_power_cancel

end WolstenholmePrime.BinomialRows
