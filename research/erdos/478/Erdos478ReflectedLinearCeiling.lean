import Erdos478LinearSchurBitLengths
import Erdos478ManyReflectedWitnesses

/-! Excluding a product of previously found primes preserves a ceiling
linear in both the orbit degree and the logarithmic witness-count parameter. -/
namespace Erdos478.TrimmedSchur
open Finset EffectiveResolvent ReflectedOrbit

def linearScale (n L : ℕ) := (2*n+4)^19*orbitDegree n*(L+1)
def linearCeiling (n L : ℕ) := 2^(linearScale n L)

theorem square_relation (n L : ℕ) : orbitCeiling n L=2^((linearScale n L)^2) := by
  unfold orbitCeiling linearScale
  congr 1
  ring

theorem linear_avoiding {n L C : ℕ} (hn : 0 < n) (hC : 0 < C) (ch : C ≤ (linearCeiling n L)^(2^L)) :
    ∃ p ≤ linearCeiling n L,CompleteEvenWitness n p ∧ ¬p∣C := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let r : Fin n ↪ ℕ := ⟨fun i ↦ i.val+1,fun i j h ↦ Fin.ext (by dsimp at h;omega)⟩
  have hr (i : Fin n) : 0 < r i := Nat.succ_pos _
  have hu (i : Fin n) : 2*r i+1 ≤ 2*n+1 := by change 2*(i.val+1)+1 ≤ 2*n+1;omega
  obtain ⟨e,de,p,lp,prime,away,split,simple,count⟩ :=
    even_orbit_deficit r hr (2*n+1) C hu hC trimmedPrimeMethod
  let b := 2*n+4
  let A := b^2
  let D := pairedDegrees n
  let U := 2*n+1
  let V := wordBound (pairCount n) D U
  let B := (2*U)^((2*pairCount n)^2)*(2*V)^(D^2)
  change e ≤ orbitDegree n at de
  rw [Nat.mul_assoc] at lp
  change p ≤ primeBound e V (C*B) at lp
  change _+2*pairCount n ≤ p-1 at count
  rw [twice_pairCount] at count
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
  refine ⟨p,lp.trans (limit.trans (Nat.pow_le_pow_right (by decide) ?_)),⟨prime,split,simple,count⟩,away⟩
  change b^18*(L+1)*orbitDegree n ≤ b^19*orbitDegree n*(L+1)
  rw [mul_right_comm (b^18)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by dsimp [b];omega : 0 < b) (by decide : 18 ≤ 19)))

open scoped Classical in
theorem many_linear_witnesses (n L : ℕ) (hn : 0 < n) :
    2^L < ((range (linearCeiling n L+1)).filter (CompleteEvenWitness n)).card :=
  count_of_avoidance (by unfold linearCeiling;positivity) _ (fun _ h ↦ h.1.pos)
    (fun _ hC hbound ↦ linear_avoiding hn hC hbound)

end Erdos478.TrimmedSchur

#print axioms Erdos478.TrimmedSchur.linearScale
#print axioms Erdos478.TrimmedSchur.linearCeiling
#print axioms Erdos478.TrimmedSchur.square_relation
#print axioms Erdos478.TrimmedSchur.linear_avoiding
#print axioms Erdos478.TrimmedSchur.many_linear_witnesses
