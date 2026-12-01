import Green51SparseOrbitCellPairs

/-! # Counting assignments with two distinguished summands -/

open scoped Pointwise

open Finset
open scoped Classical

namespace Green51SparseOrbitCounts

variable {V ι : Type*} [AddCommGroup V]

noncomputable def pairRows (D : Finset V) (a : V) : Finset (V×V) :=
  (D ×ˢ D).filter (fun w => w.1+w.2+a∈D)

noncomputable def pairExtensions (S : Finset ι) (D : Finset V) (shift : ι → V) :
    Finset (ι×(V×V)) :=
  (S ×ˢ (D ×ˢ D)).filter (fun w => w.2.1+w.2.2+shift w.1∈D)

theorem pair_fibres (S : Finset ι) (D : Finset V) (shift : ι → V) :
    (pairExtensions S D shift).card=∑ a∈S,(pairRows D (shift a)).card := by
  classical
  unfold pairExtensions
  rw [card_filter,sum_product]
  apply sum_congr rfl
  intro a _
  exact (card_filter ..).symm

noncomputable def draws (D : Finset V) (n : ℕ) : Finset (Fin n → V) :=
  Fintype.piFinset (fun _ => D)

theorem draws_card (D : Finset V) (n : ℕ) : (draws D n).card=D.card^n := by
  simp [draws,Fintype.card_piFinset]

theorem extension_bound (D : Finset V) (n : ℕ) (shift : (Fin n → V) → V) {ε : ℝ}
    (pairBound : ∀ a, ((pairRows D a).card:ℝ)≤(D.card:ℝ)^2*ε) :
    ((pairExtensions (draws D n) D shift).card:ℝ)≤(D.card:ℝ)^(n+2)*ε := by
  rw [pair_fibres,Nat.cast_sum]
  calc
    _ ≤ ∑ _∈draws D n,(D.card:ℝ)^2*ε := sum_le_sum (fun a _ => pairBound (shift a))
    _ = _ := by rw [sum_const,nsmul_eq_mul,draws_card,Nat.cast_pow,pow_add,mul_assoc]

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.pairRows
#print axioms Green51SparseOrbitCounts.pairExtensions
#print axioms Green51SparseOrbitCounts.pair_fibres
#print axioms Green51SparseOrbitCounts.draws
#print axioms Green51SparseOrbitCounts.draws_card
#print axioms Green51SparseOrbitCounts.extension_bound
