import CarmichaelTotientValuationDivisors

/-! # Divisibility marks on translated positive intervals -/

open Finset
namespace CarmichaelTotient.LocalMultiplicities

def mark (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

theorem prefix_mass (d X : ℕ) :
    (∑ i ∈ range X, mark d (i+1)) = ((X/d:ℕ):ℝ) := by
  classical
  rw [←Nat.card_multiples]
  simp [mark,Finset.sum_boole]

theorem interval_mass (d A H : ℕ) :
    (∑ i ∈ range H, mark d (A+i+1)) =
      (((A+H)/d:ℕ):ℝ)-((A/d:ℕ):ℝ) := by
  have h := prefix_mass d (A+H)
  rw [sum_range_add,prefix_mass] at h
  linarith

private theorem floor_error (x : ℕ) {d : ℕ} (dp : 0 < d) :
    (x:ℝ)/d-1 ≤ ((x/d:ℕ):ℝ) ∧ ((x/d:ℕ):ℝ) ≤ (x:ℝ)/d := by
  refine ⟨?_,Nat.cast_div_le⟩
  have h := Nat.mod_add_div x d
  have r := Nat.mod_lt x dp
  have raw : x < (x/d+1)*d := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (x/d) d]
    omega
  have realBound : (x:ℝ) < (((x/d:ℕ):ℝ)+1)*d := by exact_mod_cast raw
  have lt := (div_lt_iff₀ (show (0:ℝ)<d by exact_mod_cast dp)).mpr realBound
  linarith

theorem interval_error (A H : ℕ) {d : ℕ} (dp : 0 < d) :
    |(∑ i ∈ range H, mark d (A+i+1))-(H:ℝ)/d| ≤ 1 := by
  rw [interval_mass]
  obtain ⟨l,u⟩ := floor_error (A+H) dp
  obtain ⟨v,w⟩ := floor_error A dp
  simp only [Nat.cast_add,add_div] at l u
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem mark_pair {p q : ℕ} (cp : p.Coprime q) (n : ℕ) :
    mark p n * mark q n = mark (p*q) n := by
  by_cases hp : p ∣ n <;> by_cases hq : q ∣ n
  · simp [mark,hp,hq,cp.mul_dvd_of_dvd_of_dvd hp hq]
  · have neg : ¬p*q ∣ n := fun h ↦ hq ((dvd_mul_left q p).trans h)
    simp [mark,hp,hq,neg]
  · have neg : ¬p*q ∣ n := fun h ↦ hp ((dvd_mul_right p q).trans h)
    simp [mark,hp,hq,neg]
  · have neg : ¬p*q ∣ n := fun h ↦ hp ((dvd_mul_right p q).trans h)
    simp [mark,hp,hq,neg]

end CarmichaelTotient.LocalMultiplicities

#print axioms CarmichaelTotient.LocalMultiplicities.prefix_mass
#print axioms CarmichaelTotient.LocalMultiplicities.interval_mass
#print axioms CarmichaelTotient.LocalMultiplicities.interval_error
#print axioms CarmichaelTotient.LocalMultiplicities.mark_pair
