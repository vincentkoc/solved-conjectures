import Green51PrimeTupleProducts

/-! # Grouping reciprocal prime tuples by their integer product -/

open scoped Pointwise

namespace Green51OrdinaryPrimeSpectra

open Finset Green51PrimeTupleSpectra
open scoped Classical BigOperators

noncomputable def copies (r X k : ℕ) : ℕ :=
  (univ.filter (fun s : Fin r → ↥X.primesLE => key s = k)).card

noncomputable def harmonic (s : Finset ℕ) : ℝ := ∑ k ∈ s, (k : ℝ)⁻¹

theorem expectation (r X : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Green51PrimeTupleSpectra.expect (sampleWeight X) (fun s : Fin r → ↥X.primesLE => if P (key s) then 1 else 0) *
        (mass X)^r =
      ∑ k ∈ (range (X^r+1)).filter P, (copies r X k : ℝ) * (k : ℝ)⁻¹ := by
  let w := fun k : ℕ => (k : ℝ)⁻¹ * (if P k then (1:ℝ) else 0)
  have rearr := sum_fiberwise_of_maps_to (s:=univ) (t:=range (X^r+1)) (g:=@key r X)
    (fun s _ => mem_range.mpr (Nat.lt_succ_of_le (key_le s))) (fun s => w (key s))
  have fibre (k : ℕ) :
      (∑ s ∈ univ.filter (fun s : Fin r → ↥X.primesLE => key s=k), w (key s)) =
        (copies r X k : ℝ) * w k := by
    calc
      _ = ∑ s ∈ univ.filter (fun s : Fin r → ↥X.primesLE => key s=k), w k :=
        sum_congr rfl (fun s h => congrArg w (mem_filter.mp h).2)
      _ = _ := by simp [copies]
  rw [sum_filter]
  calc
    _ = ∑ s : Fin r → ↥X.primesLE, w (key s) := by
      unfold Green51PrimeTupleSpectra.expect
      rw [sum_mul]
      apply sum_congr rfl
      intro s _
      by_cases two : 2 ≤ X
      · rw [weight_product]
        dsimp only [w]
        field_simp [(mass_pos two).ne']
      · by_cases zero : r=0
        · subst r; simp [w, key]
        · have i : Fin r := ⟨0, Nat.pos_of_ne_zero zero⟩
          have prime := Nat.mem_primesLE.mp (s i).property
          have pos := prime.2.two_le
          omega
    _ = _ := by
      rw [←rearr]
      apply sum_congr rfl
      intro k _
      rw [fibre]
      by_cases pk : P k <;> simp [w,pk]

theorem failure_sum (r X : ℕ) :
    Green51PrimeTupleSpectra.failure r X * (mass X)^r =
      ∑ k ∈ (range (X^r+1)).filter (fun k => ¬ Captures r k),
        (copies r X k : ℝ) * (k : ℝ)⁻¹ := by
  have t := expectation r X (fun k => ¬ Captures r k)
  have swap (s : Fin r → ↥X.primesLE) :
      (if ¬ Captures r (key s) then (1:ℝ) else 0) =
        (if Captures r (key s) then 0 else 1) := by
    by_cases h : Captures r (key s) <;> simp [h]
  simp_rw [swap] at t
  exact t

theorem success_sum {r X : ℕ} (large : 2 ≤ X) :
    (1-Green51PrimeTupleSpectra.failure r X) * (mass X)^r =
      ∑ k ∈ (range (X^r+1)).filter (Captures r),
        (copies r X k : ℝ) * (k : ℝ)⁻¹ := by
  rw [←expectation]
  congr 1
  have norm := total (ι:=Fin r) (sampleWeight X) (weight_total large)
  conv_lhs => rw [←norm]
  unfold Green51PrimeTupleSpectra.failure Green51PrimeTupleSpectra.expect
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  by_cases h : Captures r (key s) <;> change _ - _ * (if Captures r (key s) then (0:ℝ) else 1) = _ * (if Captures r (key s) then 1 else 0) <;> simp [h]

theorem raw_test {r X : ℕ} (rp : 0 < r) (P : ℕ → Prop) [DecidablePred P] :
    harmonic ((range (X+1)).filter (fun k => Squarefree k ∧ k.primeFactors.card=r ∧ P k)) ≤
      Green51PrimeTupleSpectra.expect (sampleWeight X) (fun s : Fin r → ↥X.primesLE =>
        if P (key s) then 1 else 0) * (mass X)^r := by
  rw [expectation]
  let S := (range (X+1)).filter (fun k => Squarefree k ∧ k.primeFactors.card=r ∧ P k)
  have inc : S ⊆ (range (X^r+1)).filter P := by
    intro k h
    obtain ⟨m,_,_,pk⟩ := mem_filter.mp h
    have le : X ≤ X^r := by
      by_cases z : X=0
      · simp [z]
      · simpa using Nat.pow_le_pow_right (Nat.pos_of_ne_zero z) rp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp m; omega),pk⟩
  calc
    _ ≤ ∑ k ∈ S, (copies r X k : ℝ)*(k:ℝ)⁻¹ := by
      apply sum_le_sum
      intro k h
      obtain ⟨m,sf,ct,_⟩ := mem_filter.mp h
      obtain ⟨s,hs⟩ := tuple_of_squarefree sf ct (Nat.le_of_lt_succ (mem_range.mp m))
      have pos : 0 < copies r X k := card_pos.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast pos)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by positivity)

end Green51OrdinaryPrimeSpectra

#print axioms Green51OrdinaryPrimeSpectra.copies
#print axioms Green51OrdinaryPrimeSpectra.harmonic
#print axioms Green51OrdinaryPrimeSpectra.expectation
#print axioms Green51OrdinaryPrimeSpectra.failure_sum
#print axioms Green51OrdinaryPrimeSpectra.success_sum
#print axioms Green51OrdinaryPrimeSpectra.raw_test
