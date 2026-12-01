import Erdos478CyclotomicBitBudget

/-! Split one exponential budget between the prescribed modulus and the
number of primes. The full original list of factorial gaps survives. -/
namespace Erdos478.CyclotomicWitness
open Finset EffectiveResolvent ReflectedOrbit TrimmedSchur
open scoped Classical

def periodBudget (n d : ℕ) := n*(n+1)/(8*d)

theorem marked_count (n h L : ℕ) (hn : 0 < n) (hh : 1 < h) (size : h≤2^((2*n+4)^4)) :
    2^L < ((range (Ceiling n h L+1)).filter (Witness n h)).card :=
  count_of_avoidance (by unfold Ceiling;positivity) _ (fun _ w ↦ w.1.1.pos)
    (fun _ positive cap ↦ marked_avoiding hn hh size positive cap)

theorem ceiling_fits {n h d : ℕ} (hd : 0 < d) (hn : 300*d≤n) (hs : h≤2^(periodBudget n d)) :
    Ceiling n h (2^(periodBudget n d)) ≤ linearCeiling n (witnessBudget n d) := by
  let b := 2*n+4
  let j := periodBudget n d
  have n4 : 4≤n := by omega
  have big : 11*b≤j := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<8*d)).mpr
    have x : 11*b≤33*n := by dsimp [b];omega
    calc 11*b*(8*d) ≤ 33*n*(8*d) := Nat.mul_le_mul_right _ x
         _ = n*(264*d) := by ring
         _ ≤ n*(n+1) := Nat.mul_le_mul_left _ (by omega)
  have pos : 1≤j := by dsimp [b] at big;omega
  have j8 : 8*j≤n*(n+1)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    have h := Nat.div_mul_le_self (n*(n+1)) (8*d)
    simpa only [j,periodBudget,mul_assoc,mul_left_comm,mul_comm] using h
  have pg : b^11≤2^j := by
    have := pow_bound (Nat.lt_two_pow_self.le : b≤2^b) (le_refl 11)
    exact this.trans (Nat.pow_le_pow_right (by decide) (by simpa [mul_comm] using big))
  have budget : (2:ℕ)^j+1≤2^(j+1) := by
    rw [pow_succ];have := Nat.one_le_two_pow (n:=j);omega
  have ex := mul_bound (mul_bound pg ((Nat.totient_le h).trans hs)) budget
  have cut : b^11*h.totient*(2^j+1)≤2^(n*(n+1)/d)+1 := by
    apply ex.trans
    exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : j+j+(j+1)≤n*(n+1)/d)).trans (Nat.le_succ _)
  apply Nat.pow_le_pow_right (by decide)
  change b^30*(h.totient*orbitDegree n)*(2^j+1)≤b^19*orbitDegree n*(2^(n*(n+1)/d)+1)
  calc _ = (b^19*orbitDegree n)*(b^11*h.totient*(2^j+1)) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ cut

theorem simultaneous_counts {n d X : ℕ} (hd : 0 < d) (hn : 300*d≤n)
    (limit : linearCeiling n (witnessBudget n d)≤X) (h : ℕ) (hh : 1 < h) (hs : h≤2^(periodBudget n d)) :
    2^(2^(periodBudget n d)) < ((range (X+1)).filter (Witness n h)).card := by
  have size : h≤2^((2*n+4)^4) := by
    apply hs.trans (Nat.pow_le_pow_right (by decide) ?_)
    apply (Nat.div_le_self ..).trans
    ring_nf
    omega
  apply (marked_count n h _ (by omega) hh size).trans_le
  exact card_le_card (filter_subset_filter _ (range_mono (Nat.add_le_add_right ((ceiling_fits hd hn hs).trans limit) 1)))

#print axioms periodBudget
#print axioms marked_count
#print axioms ceiling_fits
#print axioms simultaneous_counts
end Erdos478.CyclotomicWitness
