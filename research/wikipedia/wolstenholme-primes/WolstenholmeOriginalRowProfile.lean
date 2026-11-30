import WolstenholmeExactPairCounts

/-! An exact dichotomy at the modulus in the original conjecture. -/
namespace WolstenholmePrime.BinomialRows
open Finset

theorem whole_row {p j : ℕ} (hp : p.Prime) (large : 7<p) (hj : j≤5) :
    (row p 1 ≡ 1 [MOD p^j]) ↔ ∀ a, row p a ≡ 1 [MOD p^j] := by
  refine ⟨?_,fun all => all 1⟩
  intro base a
  obtain ⟨c,sec⟩ := strong_calibration hp large
  obtain ⟨t,u⟩ := sec 0 a
  obtain ⟨v,z⟩ := sec 0 1
  have zero : row p 0=1 := by simp [row]
  rw [zero] at u z
  norm_num only [shape,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,zero_sub,one_add_one_eq_two] at u z
  let F : ℤ := (p-1).factorial
  have nf : ¬ (p:ℤ) ∣ F := fun d =>
    (hp.coprime_iff_not_dvd.mp (hp.coprime_factorial_of_lt (show p-1<p by omega))) (Int.natCast_dvd_natCast.mp d)
  have nt : ¬ (p:ℤ) ∣ 2 := by exact_mod_cast (show ¬p ∣ 2 from fun d => (not_le.mpr (show 2<p by omega)) (Nat.le_of_dvd (by decide) d))
  have nn : ¬(p:ℤ) ∣ 2*F := fun d => ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp d).elim nt nf
  have eq : (1-(row p a:ℤ))*(2*F) =
      shape a*(F*(1-(row p 1:ℤ))+(p:ℤ)^5*(2*(v-t))) := by
    dsimp [F,shape]
    linear_combination 2*u-((a:ℤ)*(a+1))*z
  rw [Nat.modEq_iff_dvd,Int.natCast_pow,Int.natCast_one] at base ⊢
  apply (prime_power_cancel (Nat.prime_iff_prime_int.mp hp) nn j).mp
  rw [eq]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right base F)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _)) _

theorem original_row_iff (p : ℕ) : WolstenholmePrime.IsWolstenholmePrime p ↔
    7<p ∧ p.Prime ∧ ∀ a : ℕ, row p a ≡ 1 [MOD p^4] := by
  rw [original_test]
  constructor
  · rintro ⟨large,hp,test⟩
    exact ⟨large,hp,(whole_row hp large (by decide : 4≤5)).mp test⟩
  · rintro ⟨large,hp,all⟩
    exact ⟨large,hp,all 1⟩

theorem ordinary_fourth_roots {p : ℕ} (hp : p.Prime) (large : 7<p)
    (non : ¬ WolstenholmePrime.IsWolstenholmePrime p) (a : ℕ) :
    row p a ≡ 1 [MOD p^4] ↔ p ∣ a ∨ p ∣ a+1 := by
  have h := non_wolstenholme_collisions hp large non a 0 1
  have z : row p 0=1 := by simp [row]
  simpa only [z,Nat.reduceAdd,pow_one,zero_mul,Nat.modEq_zero_iff_dvd,hp.dvd_mul] using h

theorem original_infinitude_iff : (type_of% @WolstenholmePrime.wolstenholme_prime_infinite) ↔
    {p : ℕ | 7<p ∧ p.Prime ∧ ∀ a : ℕ, row p a ≡ 1 [MOD p^4]}.Infinite := by
  simp only [original_row_iff]

open scoped Classical in
theorem fourth_collision_dichotomy {p : ℕ} (hp : p.Prime) (large : 7<p) :
    collisionCount p 3 1 = if WolstenholmePrime.IsWolstenholmePrime p then p^2 else 2*p-1 := by
  classical
  split_ifs with special
  · have all := ((original_row_iff p).mp special).2.2
    unfold collisionCount
    rw [filter_eq_self.mpr (fun z _ => (all z.1).trans (all z.2).symm)]
    simp [sq]
  · have h := third_order_pair_count hp large special 1
    simp only [pow_one,Nat.sub_self,pow_zero,mul_one,one_mul] at h
    omega

theorem original_collision_iff {p : ℕ} (hp : p.Prime) (large : 7<p) :
    WolstenholmePrime.IsWolstenholmePrime p ↔ collisionCount p 3 1=p^2 := by
  rw [fourth_collision_dichotomy hp large]
  split_ifs with h
  · simp [h]
  · have small : 2*p-1<p^2 := by nlinarith [Nat.sub_le (2*p) 1,Nat.mul_self_le_mul_self (show 2≤p-1 by omega),Nat.sub_add_cancel (show 1≤p by omega)]
    simp [h,small.ne]

#print axioms WolstenholmePrime.BinomialRows.whole_row
#print axioms WolstenholmePrime.BinomialRows.original_row_iff
#print axioms WolstenholmePrime.BinomialRows.ordinary_fourth_roots
#print axioms WolstenholmePrime.BinomialRows.original_infinitude_iff
#print axioms WolstenholmePrime.BinomialRows.fourth_collision_dichotomy
#print axioms WolstenholmePrime.BinomialRows.original_collision_iff

end WolstenholmePrime.BinomialRows
