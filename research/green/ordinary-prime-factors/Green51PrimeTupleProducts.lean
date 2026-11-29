import Green51ReciprocalPrimeTupleLaw

/-! # Products of ordered prime samples and their reciprocal weights -/

open scoped Pointwise

namespace Green51OrdinaryPrimeSpectra

open Finset Green51PrimeTupleSpectra
open scoped Classical BigOperators

def key {r X : ℕ} (s : Fin r → ↥X.primesLE) : ℕ := ∏ i, (s i).val

theorem positive {r X : ℕ} (s : Fin r → ↥X.primesLE) : 0 < key s :=
  prod_pos fun i _ => (Nat.mem_primesLE.mp (s i).property).2.pos

theorem coordinate_le {r X : ℕ} (s : Fin r → ↥X.primesLE) (i : Fin r) :
    (s i).val ∈ (key s).primeFactors :=
  Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp (s i).property).2,
    dvd_prod_of_mem (fun j => (s j).val) (mem_univ i), (positive s).ne'⟩

theorem key_le {r X : ℕ} (s : Fin r → ↥X.primesLE) : key s ≤ X^r := by
  calc
    key s ≤ ∏ _ : Fin r, X := Finset.prod_le_prod' (fun i _ => (Nat.mem_primesLE.mp (s i).property).1)
    _ = _ := by simp

theorem weight_product {r X : ℕ} (s : Fin r → ↥X.primesLE) :
    (∏ i, sampleWeight X (s i)) = ((key s : ℕ) : ℝ)⁻¹ / (mass X)^r := by
  simp [key, sampleWeight, prod_div_distrib, prod_inv_distrib]

theorem multiplicity_bound {r X k : ℕ} (count : k.primeFactors.card = r) :
    (univ.filter (fun s : Fin r → ↥X.primesLE => key s = k)).card ≤ r^r := by
  let S := univ.filter (fun s : Fin r → ↥X.primesLE => key s = k)
  let f (s : ↥S) (i : Fin r) : ↥k.primeFactors := ⟨(s.val i).val, by
    have h := coordinate_le s.val i
    rwa [(mem_filter.mp s.property).2] at h⟩
  have hf : Function.Injective f := by
    intro s t eq
    apply Subtype.ext
    funext i
    exact Subtype.ext (congrArg (fun p : ↥k.primeFactors => p.val) (congrFun eq i))
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, count] at h
  exact h

theorem tuple_of_squarefree {r X k : ℕ} (sf : Squarefree k) (count : k.primeFactors.card = r)
    (bound : k ≤ X) : ∃ s : Fin r → ↥X.primesLE, key s = k := by
  let e : Fin r ≃ ↥k.primeFactors := Fintype.equivOfCardEq (by simp [count])
  let s (i : Fin r) : ↥X.primesLE := ⟨(e i).val, by
    have h := Nat.mem_primeFactors.mp (e i).property
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero h.2.2) h.2.1).trans bound, h.1⟩⟩
  refine ⟨s, ?_⟩
  calc
    key s = ∏ p : ↥k.primeFactors, p.val := e.prod_comp Subtype.val
    _ = ∏ p ∈ k.primeFactors, p := by
      simpa only [attach_eq_univ, id_eq] using prod_attach k.primeFactors id
    _ = k := Nat.prod_primeFactors_of_squarefree sf

end Green51OrdinaryPrimeSpectra

#print axioms Green51OrdinaryPrimeSpectra.key
#print axioms Green51OrdinaryPrimeSpectra.positive
#print axioms Green51OrdinaryPrimeSpectra.coordinate_le
#print axioms Green51OrdinaryPrimeSpectra.key_le
#print axioms Green51OrdinaryPrimeSpectra.weight_product
#print axioms Green51OrdinaryPrimeSpectra.multiplicity_bound
#print axioms Green51OrdinaryPrimeSpectra.tuple_of_squarefree
