import Erdos478EvenOrbitDeficit
import Erdos478CompleteEvenCeiling

/-! A constructive factorial-deficit prime bound in terms of the exact number of oriented pair orderings. -/
namespace Erdos478.ReflectedOrbit
open Finset Polynomial EffectiveResolvent
noncomputable section

def orbitDegree (n : ℕ) := ∏ i : Fin n,2^(i.val+1)*(i.val+1).factorial

theorem orbitDegree_pos (n : ℕ) : 0<orbitDegree n := by
  unfold orbitDegree
  exact Finset.prod_pos fun i _ => Nat.mul_pos (by positivity) (Nat.factorial_pos _)

theorem orbitDegree_le_words (n : ℕ) : orbitDegree n≤pairedDegrees n := by
  unfold orbitDegree pairedDegrees
  apply Finset.prod_le_prod'
  intro i _
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.factorial_le_pow _)

theorem orbit_deficit_ceiling (n : ℕ) (hn : 0<n) :
    ∃ p≤2^((2*n+4)^34*(orbitDegree n)^2),CompleteEvenWitness n p := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let r : Fin n ↪ ℕ := ⟨fun i => i.val+1,fun i j h => Fin.ext (by dsimp at h; omega)⟩
  have hr (i : Fin n) : 0<r i := Nat.succ_pos _
  have hu (i : Fin n) : 2*r i+1≤2*n+1 := by change 2*(i.val+1)+1≤2*n+1; omega
  obtain ⟨e,degree,p,limit,prime,_,split,simple,count⟩ :=
    even_orbit_deficit r hr (2*n+1) 1 hu (by decide) sievedSchur
  let b := 2*n+4
  let A := b^2
  let D := pairedDegrees n
  let U := 2*n+1
  let V := wordBound (pairCount n) D U
  let B := (2*U)^((2*pairCount n)^2)*(2*V)^(D^2)
  change e≤orbitDegree n at degree
  simp only [one_mul] at limit
  change p ≤ sievedSchurBound e V B at limit
  change _+2*pairCount n≤p-1 at count
  rw [twice_pairCount] at count
  have large : 4≤A := by dsimp [A,b]; ring_nf; omega
  obtain ⟨words,mass,height,bad⟩ := paired_sizes n
  have small := degree.trans ((orbitDegree_le_words n).trans (words.trans mass))
  have bits : sieveBits e B≤A^6 := bit_budget large mass small bad
  have size := schur_bound_of_bits degree small height bits
  have ceiling := size.trans (Nat.pow_le_pow_right (by decide : 0<2)
    (base_exponent_bound A (orbitDegree n) large (orbitDegree_pos n)))
  have exponent : A^17=b^34 := by simp [A,←pow_mul]
  rw [exponent] at ceiling
  exact ⟨p,limit.trans ceiling,prime,split,simple,count⟩

#print axioms orbitDegree
#print axioms orbitDegree_pos
#print axioms orbitDegree_le_words
#print axioms orbit_deficit_ceiling
end
end Erdos478.ReflectedOrbit