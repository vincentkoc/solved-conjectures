import Green51OddCircuitBasis

/-! # Odd zero sums in the upper Hamming layers -/

open Finset Green53ParityThreshold
open scoped Classical Pointwise
namespace Green51TopLayers

/-- The zero coordinates of a binary vector. -/
def zeros {n : ℕ} (x : 𝔽₂ n) : Finset (Fin n) := univ.filter fun i => x i = 0

/-- All binary directions having at most `d` zero coordinates. -/
def topLayers (n d : ℕ) : Finset (𝔽₂ n) := univ.filter fun x => (zeros x).card ≤ d

/-- A set of zero coordinates determines a direction. -/
def off {n : ℕ} (s : Finset (Fin n)) : 𝔽₂ n := fun i => if i ∈ s then 0 else 1

@[simp] theorem zeros_off {n : ℕ} (s : Finset (Fin n)) : zeros (off s) = s := by
  ext i
  simp [zeros, off]

@[simp] theorem off_zeros {n : ℕ} (x : 𝔽₂ n) : off (zeros x) = x := by
  funext i
  rcases (show ∀ b : F, b = 0 ∨ b = 1 from by decide) (x i) with h|h <;> simp [off, zeros, h]

/-- The zero positions of any odd zero sum cover the whole coordinate set. -/
theorem zeros_cover {n : ℕ} (R : Finset (𝔽₂ n)) (odd : Odd R.card)
    (zero : (∑ x ∈ R, x) = 0) : R.biUnion zeros = univ := by
  apply eq_univ_of_forall
  intro i
  by_contra absent
  have one (x) (hx : x ∈ R) : x i = 1 := by
    rcases (show ∀ b : F, b = 0 ∨ b = 1 from by decide) (x i) with h|h
    · exact (absent (mem_biUnion.mpr ⟨x, hx, by simp [zeros, h]⟩)).elim
    · exact h
  have eq := congrFun zero i
  simp only [Finset.sum_apply, Pi.zero_apply] at eq
  rw [sum_eq_card_nsmul one] at eq
  have even : 2 ∣ R.card := by simpa only [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] using eq
  exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr even)

/-- The rank divided by the number of allowed zeros bounds every odd dependence. -/
theorem odd_rank_bound {n d : ℕ} (R : Finset (𝔽₂ n)) (sub : R ⊆ topLayers n d)
    (odd : Odd R.card) (zero : (∑ x ∈ R, x) = 0) : n ≤ d * R.card := by
  calc
    n = (R.biUnion zeros).card := by rw [zeros_cover R odd zero]; simp
    _ ≤ ∑ x ∈ R, (zeros x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ R, d := sum_le_sum fun x hx => (mem_filter.mp (sub hx)).2
    _ = d * R.card := by simp [Nat.mul_comm]

end Green51TopLayers

#print axioms Green51TopLayers.zeros
#print axioms Green51TopLayers.topLayers
#print axioms Green51TopLayers.off
#print axioms Green51TopLayers.zeros_off
#print axioms Green51TopLayers.off_zeros
#print axioms Green51TopLayers.zeros_cover
#print axioms Green51TopLayers.odd_rank_bound
