import Green51ProductHarmonicBounds

/-! # Reciprocal mass of squarefree prefixes having a large prime factor -/

open scoped Pointwise

namespace Green51OrdinaryPrimeSpectra

open Finset Green51PrimeTupleSpectra
open scoped Classical BigOperators

noncomputable def roughPrefix (r X Y : ℕ) := (range (X+1)).filter fun k =>
  Squarefree k ∧ k.primeFactors.card = r ∧ ∃ p ∈ k.primeFactors, Y ≤ p

theorem one_tail {X Y D : ℕ} (two : 2 ≤ X) (start : 2 ≤ Y) (top : X ≤ Y^D) :
    (∑ p : ↥X.primesLE, sampleWeight X p*(if Y ≤ p.val then 1 else 0)) ≤ (2*D:ℝ)/mass X := by
  rw [prime_weight_filter X (fun p => Y ≤ p)]
  apply div_le_div_of_nonneg_right _ (mass_pos two).le
  apply le_trans _ (power_band_bound start D)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro p h
  obtain ⟨mem,lo⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp mem).1.trans top,(Nat.mem_primesLE.mp mem).2⟩,lo⟩

theorem tail_bound {r X Y D : ℕ} (two : 2 ≤ X) (start : 2 ≤ Y) (top : X ≤ Y^D) :
    harmonic (roughPrefix (r+1) X Y) ≤ (r+1:ℝ)*(2*D)*(mass X)^r := by
  let alarm := fun (p : ↥X.primesLE) => if Y ≤ p.val then (1:ℝ) else 0
  let prop := fun k : ℕ => ∃ p ∈ k.primeFactors, Y ≤ p
  have cover (s : Fin (r+1) → ↥X.primesLE) :
      (if prop (key s) then (1:ℝ) else 0) ≤ ∑ i, alarm (s i) := by
    by_cases yes : prop (key s)
    · obtain ⟨p,hp,high⟩ := yes
      have pm := Nat.mem_primeFactors.mp hp
      obtain ⟨i,_,dv⟩ := (pm.1.prime.dvd_finsetProd_iff (fun i => (s i).val)).mp pm.2.1
      have eq := (Nat.prime_dvd_prime_iff_eq pm.1 (Nat.mem_primesLE.mp (s i).property).2).mp dv
      have on : alarm (s i)=1 := if_pos (by omega)
      rw [if_pos (show prop (key s) from ⟨p,hp,high⟩),←on]
      exact single_le_sum (f:=fun i => alarm (s i)) (fun j _ => by dsimp [alarm]; split_ifs <;> norm_num) (mem_univ i)
    · rw [if_neg yes]
      exact sum_nonneg fun i _ => by dsimp [alarm]; split_ifs <;> norm_num
  have prob : Green51PrimeTupleSpectra.expect (sampleWeight X) (fun s : Fin (r+1) → ↥X.primesLE =>
      if prop (key s) then 1 else 0) ≤ (r+1:ℝ)*((2*D:ℝ)/mass X) := by
    calc
      _ ≤ ∑ s : Fin (r+1) → ↥X.primesLE, (∏ i, sampleWeight X (s i))*(∑ i, alarm (s i)) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (cover s) (prod_nonneg fun i _ => weight_nonneg X (s i))
      _ = ∑ i : Fin (r+1), Green51PrimeTupleSpectra.expect (sampleWeight X) (fun s => alarm (s i)) := by
        simp only [mul_sum]; rw [sum_comm]; rfl
      _ ≤ ∑ _ : Fin (r+1), (2*D:ℝ)/mass X :=
        sum_le_sum fun i _ => (one_test _ (weight_total two) i alarm).le.trans (one_tail two start top)
      _ = _ := by simp
  apply (raw_test (r:=r+1) (by omega) prop).trans
  apply (mul_le_mul_of_nonneg_right prob (pow_nonneg (mass_pos two).le (r+1))).trans_eq
  rw [pow_succ (mass X) r]
  field_simp [(mass_pos two).ne'] <;> ring

end Green51OrdinaryPrimeSpectra

#print axioms Green51OrdinaryPrimeSpectra.roughPrefix
#print axioms Green51OrdinaryPrimeSpectra.one_tail
#print axioms Green51OrdinaryPrimeSpectra.tail_bound
