import Erdos478FullDeficitCongruences

/-! The height and excluded discriminants still have polynomial bit
parameters when log₂ of the prescribed order is at most (2n+4)^4. -/
namespace Erdos478.CyclotomicWitness
open Finset EffectiveResolvent ReflectedOrbit TrimmedSchur

theorem marked_sizes (n h : ℕ) (rangeH : h≤2^((2*n+4)^4)) :
    let A := (2*n+4)^3
    let N := pairCount n
    let D := h*pairedDegrees n
    let U := 2*n+1
    let V := wordBound (N+1) D U
    D ≤ 2^(A^2) ∧ V ≤ 2^(heightExp A) ∧
      ((2*U)^((2*N)^2)*h)*(2*V)^(D^2) ≤ 2^(badExp A D) := by
  let b := 2*n+4
  let A := b^3
  let N := pairCount n
  let D := h*pairedDegrees n
  let U := 2*n+1
  let V := wordBound (N+1) D U
  have baseN := twice_pairCount n
  change 2*N=n*(n+1) at baseN
  have ha : 4≤A := by dsimp [A,b];ring_nf;omega
  have hN : 2*N≤A := by rw [baseN];dsimp [A,b];ring_nf;omega
  have hn : N+1≤A := by omega
  have hu : U≤A := by dsimp [A,U,b];ring_nf;omega
  obtain ⟨words,mass,_,_⟩ := paired_sizes n
  have hwidth : D≤2^(A^2) := by
    apply (mul_bound rangeH (words.trans mass)).trans
    apply Nat.pow_le_pow_right (by decide)
    dsimp [A,b]
    ring_nf
    omega
  have expA := (Nat.lt_two_pow_self.le : A≤2^A)
  have powU := hu.trans expA
  have one : 1≤(2:ℕ)^0 := by decide
  have two : 2≤(2:ℕ)^1 := by decide
  have height := mul_bound (mul_bound (hn.trans expA) powU)
    (pow_bound (add_bound (mul_bound (hn.trans expA) (pow_bound hwidth (le_refl 2))) one) hn)
  have hV : V≤2^(heightExp A) := height
  have hE := mul_bound (mul_bound (pow_bound (mul_bound two powU) (Nat.pow_le_pow_left hN 2)) rangeH)
    (pow_bound (mul_bound two hV) (le_refl (D^2)))
  refine ⟨hwidth,hV,hE.trans (Nat.pow_le_pow_right (by decide) ?_)⟩
  change (1+A)*A^2+(2*n+4)^4+(1+heightExp A)*D^2 ≤ badExp A D
  unfold badExp
  rw [sq D]
  dsimp [A,b]
  ring_nf
  omega

#print axioms marked_sizes
end Erdos478.CyclotomicWitness
