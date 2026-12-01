import Erdos478CyclotomicWordHeight

/-! A simultaneous factorial and congruence witness, with the totient
cost in its true orbit degree. The argument permits a product of previously
selected primes to be excluded. -/
namespace Erdos478.CyclotomicWitness
open Finset EffectiveResolvent ReflectedOrbit TrimmedSchur

def Ceiling (n h L : ℕ) := 2^((2*n+4)^30*(h.totient*orbitDegree n)*(L+1))

def Witness (n h p : ℕ) : Prop := CompleteEvenWitness n p ∧ h∣p-1

theorem marked_avoiding {n h L C : ℕ} (hn : 0 < n) (hh : 1 < h) (sizeH : h≤2^((2*n+4)^4))
    (hC : 0 < C) (ch : C≤(Ceiling n h L)^(2^L)) :
    ∃ p ≤ Ceiling n h L,Witness n h p ∧ ¬p∣C := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let r : Fin n ↪ ℕ := ⟨fun i ↦ i.val+1,fun i j h ↦ Fin.ext (by dsimp at h;omega)⟩
  have hr (i : Fin n) : 0<r i := Nat.succ_pos _
  have hu (i : Fin n) : 2*r i+1≤2*n+1 := by change 2*(i.val+1)+1≤2*n+1;omega
  obtain ⟨e,de,p,lp,prime,away,order,split,simple,count⟩ := marked_even_deficit r hr (2*n+1) C h hu hC hh trimmedPrimeMethod
  let b := 2*n+4
  let A := b^3
  let D := h*pairedDegrees n
  let U := 2*n+1
  let V := wordBound (pairCount n+1) D U
  let B := ((2*U)^((2*pairCount n)^2)*h)*(2*V)^(D^2)
  change e≤h.totient*orbitDegree n at de
  rw [Nat.mul_assoc C _ h,Nat.mul_assoc C] at lp
  change p≤primeBound e V (C*B) at lp
  change _+2*pairCount n≤p-1 at count
  rw [twice_pairCount] at count
  have ha : 4≤A := by dsimp [A,b];ring_nf;omega
  obtain ⟨words,height,bad⟩ := marked_sizes n h sizeH
  have total : h.totient*orbitDegree n≤D := Nat.mul_le_mul (Nat.totient_le _) (orbitDegree_le_words n)
  have mass := total.trans words
  have base : sieveBits e B≤A^6 := bit_budget ha words (de.trans mass) bad
  let l := A*30+A^2+(L+1)+L
  have big : b≤2^A := (Nat.le_self_pow (by decide : 3≠0) b).trans Nat.lt_two_pow_self.le
  have hi := mul_bound (mul_bound (pow_bound big (le_refl 30)) mass) (Nat.lt_two_pow_self.le : L+1≤2^(L+1))
  have cl : C≤2^(2^l) := by
    rw [Ceiling,←pow_mul] at ch
    exact ch.trans (Nat.pow_le_pow_right (by decide) (mul_bound hi (le_refl (2^L))))
  have bits : sieveBits e (C*B)≤A^7*(L+1) := by
    apply (sieveBits_extra base cl).trans
    dsimp [l]
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le ha
    rw [hv]
    ring_nf
    omega
  have limit := linear_exclusion_bits ha de height bits
  rw [show A^9=b^27 by simp [A,←pow_mul]] at limit
  refine ⟨p,lp.trans (limit.trans (Nat.pow_le_pow_right (by decide) ?_)),⟨⟨prime,split,simple,count⟩,order⟩,away⟩
  rw [mul_right_comm (b^27)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by dsimp [b];omega : 0 < b) (by decide : 27≤30)))

#print axioms Ceiling
#print axioms Witness
#print axioms marked_avoiding
end Erdos478.CyclotomicWitness
