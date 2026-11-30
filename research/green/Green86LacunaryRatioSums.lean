import Green86OccupancyProduct

/-! Geometric separation controls the sum of overlaps of later frequencies. -/

namespace Green86LacunaryRatioSums

open Finset Green86OccupancyProduct

def Separated (A : Finset ℕ) (r : ℝ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i < j → r*(i:ℝ) ≤ j

theorem geometric (A : Finset ℕ) {r : ℝ} (hr : 1 < r) (space : Separated A r)
    (i : ℕ) (hi : 0 < i) (lower : ∀ j∈A, r*(i:ℝ) ≤ j) :
    ∑ j ∈ A, (i:ℝ)/j ≤ 1/(r-1) := by
  induction A using induction_on_min generalizing i with
  | empty => rw [sum_empty]; exact div_nonneg zero_le_one (by linarith)
  | insert a S small ih =>
    have out : a ∉ S := fun h => lt_irrefl a (small a h)
    have aBound := lower a (mem_insert_self a S)
    have ip : 0 < (i:ℝ) := by exact_mod_cast hi
    have ap : 0 < (a:ℝ) := (mul_pos (by linarith : 0 < r) ip).trans_le aBound
    have restricted : Separated S r := fun x hx y hy h =>
      space x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) h
    have rest := ih restricted a (by exact_mod_cast ap) (fun j hj =>
      space a (mem_insert_self _ _) j (mem_insert_of_mem hj) (small _ hj))
    have compare : (i:ℝ)/a ≤ 1/r := by
      apply (div_le_div_iff₀ ap (by linarith : 0 < r)).mpr
      linarith
    have regroup : (∑ j ∈ S, (i:ℝ)/j) = ((i:ℝ)/a)*∑ j ∈ S, (a:ℝ)/j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      field_simp
    rw [sum_insert out,regroup,←mul_one_add]
    calc
      _ ≤ (1/r)*(1+1/(r-1)) := mul_le_mul compare (by linarith) (by positivity) (by positivity)
      _ = _ := by field_simp [show r-1 ≠ 0 by linarith]; ring

theorem row {A : Finset ℕ} {r : ℝ} (hr : 1 < r) (space : Separated A r)
    (hp : ∀ i∈A, 0 < i) (i : ℕ) (hi : i∈A) :
    ∑ j ∈ later A i, (i:ℝ)/j ≤ 1/(r-1) := by
  apply geometric (later A i) hr _ i (hp i hi)
  · exact fun j hj => space i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2
  · exact fun x hx y hy lt => space x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 lt

end Green86LacunaryRatioSums

#print axioms Green86LacunaryRatioSums.Separated
#print axioms Green86LacunaryRatioSums.geometric
#print axioms Green86LacunaryRatioSums.row
