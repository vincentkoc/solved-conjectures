import Erdos478UniversalProgressionSplits

/-! The reflected-word degree, root radius and discriminant budget for the
mixed schedule are exactly the numerical inputs of the linear Schur bound. -/
namespace Erdos478.PeriodWitness
open Finset EffectiveResolvent ReflectedOrbit TrimmedSchur

theorem progression_prime {n s : ℕ} (hs : s < n) :
    ∃ p ≤ 2^((2*n+4)^18*orbitDegree n),ProgressionWitness n s p := by
  obtain ⟨e,de,p,lp,wit,_⟩ := split_schedule hs 1 (by decide) trimmedPrimeMethod
  let b := 2*n+4
  let A := b^2
  let D := pairedDegrees n
  let U := 2*n+1
  let V := wordBound (pairCount n) D U
  let B := (2*U)^((2*pairCount n)^2)*(2*V)^(D^2)
  change e ≤ orbitDegree n at de
  simp only [one_mul] at lp
  change p ≤ primeBound e V B at lp
  have large : 4 ≤ A := by dsimp [A,b];ring_nf;omega
  obtain ⟨words,mass,height,bad⟩ := paired_sizes n
  have small := de.trans ((orbitDegree_le_words n).trans (words.trans mass))
  have bits : sieveBits e B ≤ A^6 := bit_budget large mass small bad
  have ce := linear_bit_ceiling large de height bits
  have ex : A^9=b^18 := by simp [A,←pow_mul]
  rw [ex] at ce
  exact ⟨p,lp.trans ce,wit⟩

theorem progression_avoiding {n s L C : ℕ} (hs : s < n) (hC : 0 < C)
    (ch : C ≤ (linearCeiling n L)^(2^L)) :
    ∃ p ≤ linearCeiling n L,ProgressionWitness n s p ∧ ¬p∣C := by
  obtain ⟨e,de,p,lp,wit,away⟩ := split_schedule hs C hC trimmedPrimeMethod
  let b := 2*n+4
  let A := b^2
  let D := pairedDegrees n
  let U := 2*n+1
  let V := wordBound (pairCount n) D U
  let B := (2*U)^((2*pairCount n)^2)*(2*V)^(D^2)
  change e ≤ orbitDegree n at de
  rw [Nat.mul_assoc] at lp
  change p ≤ primeBound e V (C*B) at lp
  have hA : 4 ≤ A := by dsimp [A,b];ring_nf;omega
  obtain ⟨words,mass,height,bad⟩ := paired_sizes n
  have hmass := (orbitDegree_le_words n).trans (words.trans mass)
  have base : sieveBits e B ≤ A^6 := bit_budget hA mass (de.trans hmass) bad
  let l := A*19+A^2+(L+1)+L
  have big : b ≤ 2^A := (Nat.le_self_pow (by decide : 2≠0) b).trans Nat.lt_two_pow_self.le
  have hi := mul_bound (mul_bound (pow_bound big (le_refl 19)) hmass)
    (Nat.lt_two_pow_self.le : L+1 ≤ 2^(L+1))
  have cl : C ≤ 2^(2^l) := by
    rw [linearCeiling,←pow_mul] at ch
    exact ch.trans (Nat.pow_le_pow_right (by decide) (mul_bound hi (le_refl (2^L))))
  have bits : sieveBits e (C*B) ≤ A^7*(L+1) := by
    apply (sieveBits_extra base cl).trans
    dsimp [l]
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hA
    rw [hv]
    ring_nf
    omega
  have limit := linear_exclusion_bits hA de height bits
  have ex : A^9=b^18 := by simp [A,←pow_mul]
  rw [ex] at limit
  refine ⟨p,lp.trans (limit.trans (Nat.pow_le_pow_right (by decide) ?_)),wit,away⟩
  change b^18*(L+1)*orbitDegree n ≤ b^19*orbitDegree n*(L+1)
  rw [mul_right_comm (b^18)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by dsimp [b];omega : 0 < b) (by decide : 18 ≤ 19)))


open scoped Classical in
theorem progression_count {n s : ℕ} (hs : s < n) (L : ℕ) :
    2^L < ((range (linearCeiling n L+1)).filter (ProgressionWitness n s)).card :=
  count_of_avoidance (by unfold linearCeiling;positivity) _ (fun _ h ↦ h.1.pos)
    (fun _ hC hbound ↦ progression_avoiding hs hC hbound)

#print axioms progression_prime
#print axioms progression_avoiding
#print axioms progression_count
end Erdos478.PeriodWitness
