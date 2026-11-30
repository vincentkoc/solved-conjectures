import Green51ForbiddenDirectionCount

/-! # Squarefree evaluation columns of bounded degree over the binary field -/

open scoped Pointwise

open Finset Green53ParityThreshold
open scoped BigOperators Classical
namespace Green51PolynomialWitnesses

abbrev Sites (n k : ℕ) := {U : Finset (Fin n) // U.card ≤ k}
abbrev Columns (n k : ℕ) := Sites n k → F

noncomputable def column {n : ℕ} (k : ℕ) (x : 𝔽₂ n) : Columns n k :=
  fun U => if ∀ i ∈ U.val,x i = 1 then 1 else 0

def bit {n : ℕ} (x : 𝔽₂ n) : Option (Fin n) → F
  | none => 1
  | some i => x i

def sites {n k : ℕ} (a : Fin k → Option (Fin n)) : Sites n k :=
  ⟨univ.biUnion (fun j => (a j).toFinset),by
    apply (card_biUnion_le (s := univ) (t := fun j => (a j).toFinset)).trans
    calc ∑ j : Fin k,(a j).toFinset.card ≤ ∑ _ : Fin k,1 := sum_le_sum (fun j _ => by
           cases h : a j <;> simp)
         _ = k := by simp⟩

theorem read_sites {n k : ℕ} (a : Fin k → Option (Fin n)) (i : Fin n) :
    i ∈ (sites a).val ↔ ∃ j,a j = some i := by
  simp [sites,Option.mem_def]

theorem product_column {n k : ℕ} (a : Fin k → Option (Fin n)) (x : 𝔽₂ n) :
    ∏ j,bit x (a j) = column k x (sites a) := by
  classical
  by_cases full : ∀ j,bit x (a j) = 1
  · have all : ∀ i ∈ (sites a).val,x i = 1 := by
      intro i hi
      obtain ⟨j,hj⟩ := (read_sites a i).mp hi
      simpa [hj,bit] using full j
    rw [column,if_pos all]
    exact prod_eq_one (fun j _ => full j)
  · obtain ⟨j,hj⟩ := not_forall.mp full
    have zero : bit x (a j) = 0 := ((show ∀ b : F,b = 0 ∨ b = 1 by decide) _).resolve_right hj
    have bad : ¬∀ i ∈ (sites a).val,x i = 1 := by
      intro all
      cases eq : a j with
      | none => simp [eq,bit] at hj
      | some i => exact hj (by simpa [eq,bit] using all i ((read_sites a i).mpr ⟨j,eq⟩))
    rw [Finset.prod_eq_zero (mem_univ j) zero]
    simp [column,bad]

end Green51PolynomialWitnesses

#print axioms Green51PolynomialWitnesses.read_sites
#print axioms Green51PolynomialWitnesses.product_column
