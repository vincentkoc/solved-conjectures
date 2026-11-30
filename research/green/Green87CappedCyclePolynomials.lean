import Green87PrimePowerProbabilitySeparation

/-! A finite table of capped cycle multiplicities gives one rational
polynomial at the common exponential base, including the saturated cells. -/

namespace Green87CappedCyclePolynomials

open Finset Polynomial Green87PrimePowerProbabilitySeparation

def coefficient (j m : ℕ) : ℚ := (1/(j:ℚ))^m/(m.factorial:ℚ)

noncomputable def atom (j m : ℕ) : ℝ := argument j*(coefficient j m:ℝ)

noncomputable def exactPoly (L j m : ℕ) : ℚ[X] := X^(L/j)*C (coefficient j m)

theorem base_div {L j : ℕ} (hL : 0 < L) (hj : 0 < j) (hd : j∣L) :
    (argument L)^(L/j)=argument j := by
  have eq := Nat.div_mul_cancel hd
  have pos := Nat.div_pos (Nat.le_of_dvd hL hd) hj
  convert! argument_pow pos hj using 2; rw [eq]

theorem exact_eval {L j : ℕ} (hL : 0 < L) (hj : 0 < j) (hd : j∣L) (m : ℕ) :
    aeval (argument L) (exactPoly L j m)=atom j m := by
  simp [exactPoly,atom,base_div hL hj hd]
  exact mul_comm _ _

noncomputable def cell (j cap m : ℕ) : ℝ :=
  if m=cap then 1-∑ r∈range cap, atom j r else atom j m

noncomputable def cellPoly (L j cap m : ℕ) : ℚ[X] :=
  if m=cap then 1-∑ r∈range cap, exactPoly L j r else exactPoly L j m

theorem cell_eval {L j : ℕ} (hL : 0 < L) (hj : 0 < j) (hd : j∣L) (cap m : ℕ) :
    aeval (argument L) (cellPoly L j cap m)=cell j cap m := by
  by_cases eq : m=cap <;> simp [cellPoly,cell,eq,exact_eval hL hj hd]

noncomputable def table {ι : Type*} (L : ℕ) (I : Finset ι) (j cap : ι → ℕ)
    (rows : Finset (ι → ℕ)) : ℚ[X] :=
  ∑ z ∈ rows, ∏ i ∈ I, cellPoly L (j i) (cap i) (z i)

theorem table_eval {ι : Type*} {L : ℕ} (hL : 0 < L) (I : Finset ι) (j cap : ι → ℕ)
    (pos : ∀ i∈I, 0 < j i) (divides : ∀ i∈I, j i ∣ L) (rows : Finset (ι → ℕ)) :
    aeval (argument L) (table L I j cap rows)=∑ z ∈ rows, ∏ i ∈ I, cell (j i) (cap i) (z i) := by
  simp only [table,map_sum,map_prod]
  apply sum_congr rfl; intro z _
  exact prod_congr rfl (fun i hi => cell_eval hL (pos i hi) (divides i hi) _ _)

end Green87CappedCyclePolynomials

#print axioms Green87CappedCyclePolynomials.coefficient
#print axioms Green87CappedCyclePolynomials.atom
#print axioms Green87CappedCyclePolynomials.exactPoly
#print axioms Green87CappedCyclePolynomials.base_div
#print axioms Green87CappedCyclePolynomials.exact_eval
#print axioms Green87CappedCyclePolynomials.cell
#print axioms Green87CappedCyclePolynomials.cellPoly
#print axioms Green87CappedCyclePolynomials.cell_eval
#print axioms Green87CappedCyclePolynomials.table
#print axioms Green87CappedCyclePolynomials.table_eval
