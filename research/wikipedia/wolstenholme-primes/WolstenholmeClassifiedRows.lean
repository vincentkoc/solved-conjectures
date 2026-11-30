import WolstenholmeLiftedSecants
import WolstenholmeRowCollisions

/-! Original Wolstenholme tests and collisions in complete binomial rows. -/
namespace WolstenholmePrime.BinomialRows

theorem strong_calibration {p : ℕ} (hp : p.Prime) (large : 7<p) :
    ∃ c : ℤ, ∀ a b : ℕ, ∃ t : ℤ,
      ((p-1).factorial:ℤ)*((row p a:ℤ)-row p b) =
        (shape a-shape b)*((p:ℤ)^3*c+(p:ℤ)^5*t) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨h,ph⟩ := hp.odd_of_ne_two (by omega)
  have eq : p=2*h+1 := by omega
  obtain ⟨c,sec⟩ := fifth_secants eq (by omega)
  refine ⟨c,?_⟩
  intro a b
  obtain ⟨t,ht⟩ := sec (shape a) (shape b)
  exact ⟨t,by rw [mul_sub,row_eval p h eq a,row_eval p h eq b];exact ht⟩

theorem row_cube {p : ℕ} (hp : p.Prime) (large : 7<p) (a : ℕ) : row p a ≡ 1 [MOD p^3] := by
  obtain ⟨c,sec⟩ := strong_calibration hp large
  obtain ⟨t,ht⟩ := sec 0 a
  have z : row p 0=1 := by simp [row]
  rw [z] at ht
  have unit : ¬ (p:ℤ) ∣ ((p-1).factorial:ℤ) := fun d =>
    (hp.coprime_iff_not_dvd.mp (hp.coprime_factorial_of_lt (show p-1<p by omega))) (Int.natCast_dvd_natCast.mp d)
  rw [Nat.modEq_iff_dvd,Int.natCast_pow]
  apply (prime_power_cancel (Nat.prime_iff_prime_int.mp hp) unit 3).mp
  rw [mul_comm,ht]
  exact ⟨(shape 0-shape a)*(c+(p:ℤ)^2*t),by ring⟩

theorem collision_through_four {p e : ℕ} (hp : p.Prime) (large : 7<p) (he : e≤4)
    (low : row p 1 ≡ 1 [MOD p^e]) (high : ¬row p 1 ≡ 1 [MOD p^(e+1)]) (a b k : ℕ) :
    row p a ≡ row p b [MOD p^(e+k)] ↔
      a*(a+1) ≡ b*(b+1) [MOD p^k] := by
  obtain ⟨c,sec⟩ := strong_calibration hp large
  obtain ⟨t,u⟩ := sec b a
  obtain ⟨z,v⟩ := sec 1 0
  have zero : row p 0=1 := by simp [row]
  rw [zero] at v
  norm_num [shape] at v
  apply collision_of_calibration (M:=5) hp (by omega) (by omega) low high
  refine ⟨2*(t-z),?_⟩
  linear_combination 2*u-(shape b-shape a)*v

theorem non_wolstenholme_collisions {p : ℕ} (hp : p.Prime) (large : 7<p)
    (non : ¬ WolstenholmePrime.IsWolstenholmePrime p) (a b k : ℕ) :
    row p a ≡ row p b [MOD p^(3+k)] ↔ a*(a+1) ≡ b*(b+1) [MOD p^k] := by
  apply collision_through_four hp large (by decide) (row_cube hp large 1)
  exact fun h => non ((original_test p).mpr ⟨large,hp,h⟩)

theorem wolstenholme_collisions {p : ℕ} (wp : WolstenholmePrime.IsWolstenholmePrime p)
    (high : ¬row p 1 ≡ 1 [MOD p^5]) (a b k : ℕ) :
    row p a ≡ row p b [MOD p^(4+k)] ↔ a*(a+1) ≡ b*(b+1) [MOD p^k] := by
  obtain ⟨large,hp,low⟩ := (original_test _).mp wp
  exact collision_through_four hp large (by decide) low high a b k

#print axioms WolstenholmePrime.BinomialRows.strong_calibration
#print axioms WolstenholmePrime.BinomialRows.row_cube
#print axioms WolstenholmePrime.BinomialRows.collision_through_four
#print axioms WolstenholmePrime.BinomialRows.non_wolstenholme_collisions
#print axioms WolstenholmePrime.BinomialRows.wolstenholme_collisions

end WolstenholmePrime.BinomialRows
