import CunninghamArithmeticLargeSieve

/-! A lower bound for the sieve mass from all products of a fixed number of primes. -/

namespace CunninghamChain.CyclicSieve

open Finset

private lemma two_values {α : Type*} [Fintype α] [DecidableEq α] (R : Finset α) (a b : ℝ) :
    (∑ x, if x ∈ R then a else b) = R.card*a+((Fintype.card α:ℝ)-R.card)*b := by
  classical
  rw [sum_ite]
  simp [Finset.filter_not,Finset.card_sdiff_of_subset (Finset.subset_univ R),Nat.cast_sub (R.card_le_univ)]

/-- The fixed-cardinality part of the large sieve denominator, with the same
number of excluded residues at every selected modulus. -/
theorem fixed_order_sieve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℕ) [∀ i, NeZero (q i)] (cop : Pairwise (fun i j => (q i).Coprime (q j)))
    (R : (i : ι) → Finset (ZMod (q i))) (k Z r X : ℕ)
    (reg : ∀ i, (R i).card=k ∧ k<q i ∧ q i≤Z)
    (A : Finset ℕ) (inside : A ⊆ range X)
    (safe : ∀ n ∈ A, ∀ i, (n:ZMod (q i)) ∉ R i) :
    (A.card:ℝ) * ((Fintype.card ι).choose r * ((k:ℝ)/Z)^r) ≤
      2*((X:ℝ)+2*((Z^r)^2:ℕ)*harmonic ((Z^r)^2)) := by
  classical
  let D := (univ : Finset ι).powersetCard r
  let w (i : ι) : ℝ := k / ((q i:ℝ)-k)
  let v (i : ι) (a : ZMod (q i)) : ℝ := if a ∈ R i then -1 else w i
  have denom (i : ι) : 0 < (q i:ℝ)-k := sub_pos.mpr (by exact_mod_cast (reg i).2.1)
  have center (i : ι) : ∑ a, v i a = 0 := by
    dsimp only [v]
    rw [two_values,(reg i).1,ZMod.card]
    dsimp [w]; field_simp [(denom i).ne']; ring
  have energy (i : ι) : ∑ a, (v i a)^2 = q i * w i := by
    simp only [v,ite_pow]
    rw [two_values,(reg i).1,ZMod.card]
    dsimp [w]; field_simp [(denom i).ne']; ring
  have size (T : Finset ι) (ht : T∈D) : ∏ i ∈ T, q i ≤ Z^r := calc
    _ ≤ ∏ _i ∈ T, Z := prod_le_prod' fun i _ => (reg i).2.2
    _ = _ := by simp [(mem_powersetCard.mp ht).2]
  have bound := sifted_card_mul_mass q cop v w center energy D (Z^r) X size A inside
    (fun n hn i => if_neg (safe n hn i))
  have local_weight (i : ι) : (k:ℝ)/Z ≤ w i := by
    have zl : (q i:ℝ)-k ≤ Z := by
      linarith [show (q i:ℝ)≤Z by exact_mod_cast (reg i).2.2, Nat.cast_nonneg (α:=ℝ) k]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (denom i) zl
  have row (T : Finset ι) (ht : T∈D) : ((k:ℝ)/Z)^r ≤ ∏ i ∈ T, w i := calc
    _ = ∏ _i ∈ T, ((k:ℝ)/Z) := by simp only [prod_const,(mem_powersetCard.mp ht).2]
    _ ≤ _ := prod_le_prod (fun _ _ => by positivity) (fun i _ => local_weight i)
  apply le_trans _ bound
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa [D] using sum_le_sum row

end CunninghamChain.CyclicSieve

#print axioms CunninghamChain.CyclicSieve.fixed_order_sieve
