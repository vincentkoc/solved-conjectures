import Erdos478ExcludedRootPrimeMethod
import Erdos478OrbitDeficitCeiling

/-! The logarithm of the new ceiling is linear in the actual orbit degree.
The larger word discriminant enters only through its bit length. -/
namespace Erdos478.TrimmedSchur
open EffectiveResolvent ReflectedOrbit

def bitCost (b k : ℕ) := (1+heightExp b)+(1+(1+(k+k+0+1)+0+1)*5)+1

theorem estimated_bound {b e V B m k : ℕ} (degree : e ≤ m)
    (height : V ≤ 2^(heightExp b)) (budget : sieveBits e B ≤ k) :
    primeBound e V B ≤ 2^(bitCost b k*m) := by
  have raw := Nat.le_pow_clog (by decide : 1 < 2) (max (e+1) (Nat.log 2 B+1))
  have lim : max (e+1) (Nat.log 2 B+1) ≤ 2^k :=
    raw.trans (Nat.pow_le_pow_right (by decide) budget)
  have he : e ≤ 2^k := (Nat.le_succ e).trans ((le_max_left ..).trans lim)
  have hm : Nat.log 2 B ≤ 2^k := (Nat.le_succ _).trans ((le_max_right ..).trans lim)
  have one : 1 ≤ (2:ℕ)^0 := by decide
  have two : 2 ≤ (2:ℕ)^1 := by decide
  have count := add_bound (mul_bound two (add_bound (mul_bound hm he) one)) one
  have raised := pow_bound count (le_refl 5)
  have bound := add_bound (mul_bound two height) (mul_bound two raised)
  exact pow_bound bound degree

theorem linear_bit_ceiling {b e V B m : ℕ} (hb : 4 ≤ b) (degree : e ≤ m)
    (height : V ≤ 2^(heightExp b)) (budget : sieveBits e B ≤ b^6) :
    primeBound e V B ≤ 2^(b^9*m) := by
  apply (estimated_bound degree height budget).trans
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_right m
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hb
  dsimp [bitCost,heightExp]
  ring_nf
  omega

theorem linear_exclusion_bits {b e V B m L : ℕ} (hb : 4 ≤ b) (degree : e ≤ m)
    (height : V ≤ 2^(heightExp b)) (budget : sieveBits e B ≤ b^7*(L+1)) :
    primeBound e V B ≤ 2^((b^9*(L+1))*m) := by
  apply (estimated_bound degree height budget).trans
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_right m
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hb
  dsimp [bitCost,heightExp]
  ring_nf
  omega

theorem linear_orbit_prime (n : ℕ) (hn : 0 < n) :
    ∃ p ≤ 2^((2*n+4)^18*orbitDegree n),CompleteEvenWitness n p := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let r : Fin n ↪ ℕ := ⟨fun i ↦ i.val+1,fun i j h ↦ Fin.ext (by dsimp at h;omega)⟩
  have hr (i : Fin n) : 0 < r i := Nat.succ_pos _
  have hu (i : Fin n) : 2*r i+1 ≤ 2*n+1 := by change 2*(i.val+1)+1 ≤ 2*n+1;omega
  obtain ⟨e,de,p,lp,prime,_,split,simple,count⟩ := even_orbit_deficit r hr (2*n+1) 1 hu (by decide) trimmedPrimeMethod
  let b := 2*n+4
  let A := b^2
  let D := pairedDegrees n
  let U := 2*n+1
  let V := wordBound (pairCount n) D U
  let B := (2*U)^((2*pairCount n)^2)*(2*V)^(D^2)
  change e ≤ orbitDegree n at de
  simp only [one_mul] at lp
  change p ≤ primeBound e V B at lp
  change _+2*pairCount n ≤ p-1 at count
  rw [twice_pairCount] at count
  have large : 4 ≤ A := by dsimp [A,b];ring_nf;omega
  obtain ⟨words,mass,height,bad⟩ := paired_sizes n
  have small := de.trans ((orbitDegree_le_words n).trans (words.trans mass))
  have bits : sieveBits e B ≤ A^6 := bit_budget large mass small bad
  have ce := linear_bit_ceiling large de height bits
  have ex : A^9=b^18 := by simp [A,←pow_mul]
  rw [ex] at ce
  exact ⟨p,lp.trans ce,prime,split,simple,count⟩

end Erdos478.TrimmedSchur

#print axioms Erdos478.TrimmedSchur.bitCost
#print axioms Erdos478.TrimmedSchur.estimated_bound
#print axioms Erdos478.TrimmedSchur.linear_exclusion_bits
#print axioms Erdos478.TrimmedSchur.linear_bit_ceiling
#print axioms Erdos478.TrimmedSchur.linear_orbit_prime
