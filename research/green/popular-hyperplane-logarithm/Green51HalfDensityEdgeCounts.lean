import Green51OddEdgeErrors

/-! # An odd zero-sum certificate forces pair representations at half density -/

open scoped Pointwise

open Finset Green50Downsets Green53ParityThreshold Green51PopularLayers
open scoped Classical
namespace Green51PopularHyperplanes

theorem same_count {n : ℕ} (A : Finset (Cube n)) (d : Cube n) :
    (errors A d 1).card+2*A.card = 2^n+2*(representatives A d).card := by
  let f (x : Cube n) : ℕ := if x∈A then 1 else 0
  have shift : ∑ x : Cube n, f (x+d) = A.card := by
    calc _ = ∑ x, f x := Fintype.sum_equiv (Equiv.addRight d) _ _ (fun _ => rfl)
         _ = _ := by simp [f]
  have pt (x : Cube n) : (if x ∈ errors A d 1 then 1 else 0 : ℕ)+f x+f (x+d) =
      1+2*(if x ∈ representatives A d then 1 else 0 : ℕ) := by
    have he : x ∈ errors A d 1 ↔ bit A x+bit A (x+d)≠1 :=
      ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have hr : x ∈ representatives A d ↔ x∈A ∧ x+d∈A := by
      change x ∈ A.filter _ ↔ _
      simp only [mem_filter,add_comm d x]
    simp only [he,hr,bit,f]
    by_cases h : x∈A <;> by_cases h' : x+d∈A <;> simp [h,h'] <;> decide
  have eq := Finset.sum_congr (s₁:=univ) rfl fun x _ => pt x
  simp only [sum_add_distrib,←mul_sum,shift] at eq
  have single : ∑ x : Cube n, f x = A.card := by simp [f]
  simp [single,Green50Downsets.Cube] at eq
  omega

theorem odd_pairs {n : ℕ} (A D : Finset (Cube n)) (half : 2^n ≤ 2*A.card)
    (odd : Odd D.card) (loop : ∑ d ∈ D,d=0) :
    2^n ≤ 2*(∑ d ∈ D,(representatives A d).card) := by
  rw [mul_sum]
  apply (odd_walk A D odd loop).trans
  exact sum_le_sum fun d _ => by have := same_count A d; omega

end Green51PopularHyperplanes

#print axioms Green51PopularHyperplanes.same_count
#print axioms Green51PopularHyperplanes.odd_pairs
