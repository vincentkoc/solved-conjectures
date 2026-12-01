import Green51ShortShearBudgets

/-! # Puncturing and parity extension for any even erasure budget -/

open scoped Pointwise

open Finset Green51FibreBalance Green51ShortErasureBudgets Green51ShearErasureCodes
open scoped Classical BigOperators

namespace Green51FixedErasureRedundancy

theorem sum_bits {n : ℕ} (x : Bits n) : (∑ j,x j)=((wordSet n x).card:F) := by
  classical
  calc
    _ = ∑ j : Fin n, if x j≠0 then (1:F) else 0 := by
      apply sum_congr rfl
      intro j _
      have bit : ∀ u : F,u=0 ∨ u=1 := by decide
      rcases bit (x j) with h|h <;> simp [h]
    _ = _ := by rw [←sum_filter];simp [wordSet]

theorem weight_cons {n : ℕ} (a : F) (x : Bits n) :
    (wordSet (n+1) (Fin.cons a x)).card=(if a=0 then 0 else 1)+(wordSet n x).card := by
  simp [wordSet,card_filter,Fin.sum_univ_succ]

theorem prefix_weight {n s : ℕ} (v : Bits s) (B : Fin n → Bits s) (φ : Messages s) :
    (support (Fin.cons v B) φ).card=(if φ v=0 then 0 else 1)+(support B φ).card := by
  change (wordSet (n+1) (fun j => φ ((Fin.cons v B : Fin (n+1) → Bits s) j))).card=_
  have eq : (fun j => φ ((Fin.cons v B : Fin (n+1) → Bits s) j))=Fin.cons (φ v) (fun j => φ (B j)) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [eq,weight_cons]
  rfl

theorem extend_even (n s r : ℕ) : feasible n s (2*r) ↔ feasible (n+1) s (2*r+1) := by
  classical
  constructor
  · rintro ⟨B,dist⟩
    refine ⟨Fin.cons (∑ j,B j) B,?_⟩
    intro φ non
    rw [prefix_weight]
    have bound := dist φ non
    by_cases h : (support B φ).card=2*r+1
    · have odd : φ (∑ j,B j)≠0 := by
        rw [map_sum,sum_bits]
        change ((support B φ).card:F)≠0
        rw [h]
        rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,show ((2:ℕ):F)=0 by decide,zero_mul,zero_add]
        exact one_ne_zero
      rw [if_neg odd,h]
      omega
    · split <;> omega
  · rintro ⟨C,dist⟩
    let B := fun i : Fin n => C i.succ
    have eq : C=Fin.cons (C 0) B := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    refine ⟨B,?_⟩
    intro φ non
    have h := dist φ non
    rw [eq,prefix_weight] at h
    split at h <;> omega

end Green51FixedErasureRedundancy

#print axioms Green51FixedErasureRedundancy.sum_bits
#print axioms Green51FixedErasureRedundancy.weight_cons
#print axioms Green51FixedErasureRedundancy.prefix_weight
#print axioms Green51FixedErasureRedundancy.extend_even
