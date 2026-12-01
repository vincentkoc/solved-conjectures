import TaxicabQuinticCofactorPrimes

/-! Removing the common factor five gives a large unitary divisor of the represented value. -/
namespace Taxicab.FifthPowerFactors

def ramifier (x : ℕ) := if 5 ∣ x then 5 else 1
def part (a b : ℕ) := cofactor a b / ramifier (a^5+b^5)

theorem restore_part (a b : ℕ) : part a b * ramifier (a^5+b^5) = cofactor a b := by
  apply Nat.div_mul_cancel
  dsimp [ramifier]
  split_ifs with h
  · exact (five_dvd_iff _ _).mpr ((five_dvd_value _ _).mp h)
  · exact one_dvd _

theorem part_times_sum (a b : ℕ) : part a b * (a+b) = (a^5+b^5)/ramifier (a^5+b^5) := by
  have pos : 0<ramifier (a^5+b^5) := by unfold ramifier; split <;> decide
  symm
  apply Nat.div_eq_of_eq_mul_right pos
  calc
    a^5+b^5 = (a+b)*cofactor a b := (product_cofactor a b).symm
    _ = _ := by rw [← restore_part a b]; ring

theorem part_prime {a b p : ℕ} (prim : a.Coprime b) (hp : p.Prime) (hd : p ∣ part a b) :
    p ∣ a^5+b^5 ∧ ¬p ∣ a+b ∧ 5 ∣ p-1 := by
  have hc := hd.trans (Dvd.intro _ (restore_part a b))
  have hx := hc.trans (Dvd.intro_left _ (product_cofactor a b))
  have ne : p ≠ 5 := by
    rintro rfl
    have restore := restore_part a b
    rw [ramifier,if_pos hx] at restore
    obtain ⟨k,hk⟩ := hd
    have d : 5*5 ∣ cofactor a b := ⟨k,by rw [← restore,hk]; ring⟩
    exact not_twentyfive_dvd prim d
  exact ⟨hx,cofactor_prime prim hp hc ne⟩

theorem part_coprime {a b : ℕ} (prim : a.Coprime b) : (part a b).Coprime (a+b) :=
  Nat.coprime_of_dvd fun _ hp hd => (part_prime prim hp hd).2.1

private theorem fourth_bound (a b : ℕ) : (a+b)^4 ≤ 16*cofactor a b := by
  wlog ab : a ≤ b generalizing a b
  · simpa only [cofactor,add_comm b a,add_comm (b^5) (a^5)] using this b a (by omega)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ab
  by_cases z : a+t=0
  · have : a=0 ∧ t=0 := by omega
    obtain ⟨rfl,rfl⟩ := this
    decide
  rw [factor_form _ _ (by omega)]
  ring_nf
  omega

theorem sum_lt_part {a b : ℕ} (ha : 0<a) (hb : 0<b) (big : 2<a^5+b^5) :
    a+b < part a b := by
  have three : 3 ≤ a+b := by
    by_contra! h
    obtain ⟨rfl,rfl⟩ : a=1 ∧ b=1 := by omega
    norm_num at big
  have cube : 16*ramifier (a^5+b^5) < (a+b)^3 := by
    unfold ramifier
    split_ifs with h
    · have hd := (five_dvd_value _ _).mp h
      have five := Nat.le_of_dvd (by omega : 0<a+b) hd
      have le := Nat.pow_le_pow_left five 3
      omega
    · have le := Nat.pow_le_pow_left three 3
      omega
  have strict := Nat.mul_lt_mul_of_pos_right cube (by omega : 0<a+b)
  rw [← pow_succ] at strict
  have bound := fourth_bound a b
  rw [← restore_part a b] at bound
  by_contra! h
  have h' := Nat.mul_le_mul_right (ramifier (a^5+b^5)) h
  nlinarith

#print axioms Taxicab.FifthPowerFactors.restore_part
#print axioms Taxicab.FifthPowerFactors.part_times_sum
#print axioms Taxicab.FifthPowerFactors.part_prime
#print axioms Taxicab.FifthPowerFactors.part_coprime
#print axioms Taxicab.FifthPowerFactors.sum_lt_part
end Taxicab.FifthPowerFactors
