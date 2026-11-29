import Green51RadialWeightAccounting

/-! # A forbidden even distance forces a pair of terminal layers above the ball size -/

open scoped Pointwise

namespace Green51RadialBoundary

open Finset Green51SymmetricLayers
open scoped BigOperators Classical

theorem terminal_pair {n s u : ℕ} {S : Finset ℕ} (shape : n=2*(s+1)+(2*u+1))
    (big : 8*(u+2)^2 ≤ n) (space : 3*u+3 ≤ s) (inside : S ⊆ range (n+1))
    (avoid : Avoids n (2*(s+1)) S) (mass : ballSum n (s+1) < totalWeight (n.choose ·) S) :
    s ∈ S ∧ n-s ∈ S := by
  let L := lowTail (s+1) S
  let H := highTail n (s+1) S
  let D := L ∩ H
  let O := range (s+1) \ (L ∪ H)
  let w := n.choose
  have lim {i} (hi : i ∈ D) : i ≤ s := by
    have := mem_range.mp (mem_filter.mp (mem_inter.mp hi).1).1
    omega
  have av : Avoids n (n-(2*u+1)) S := by simpa only [show n-(2*u+1)=2*(s+1) by omega] using avoid
  have pay (cost : totalWeight w D ≤ totalWeight w O) : False := by
    have pair := charge_total (n:=n) (s:=s) (L:=L) (H:=H) (filter_subset ..) (filter_subset ..) cost
    have eq := weight_parts inside (by omega : 2*(s+1) ≤ n) avoid
    exact mass.not_ge (eq.le.trans pair)
  by_contra missing
  have notTop {i} (hi : i ∈ D) : i < s := by
    have le := lim hi
    by_contra! ge
    have e : i=s := by omega
    subst i
    exact missing ⟨(mem_filter.mp (mem_inter.mp hi).1).2,(mem_filter.mp (mem_inter.mp hi).2).2⟩
  have absent {i j} (hi : i ∈ D) (jcap : j ≤ s) (edge : Feasible n (2*u+1) i j) : j ∈ O :=
    mem_sdiff.mpr ⟨mem_range.mpr (by omega),duplicate_blocks av hi edge⟩
  by_cases near : ∀ i ∈ D, i+(2*u+1) ≤ s
  · apply pay
    have mapped := shift_cost w (D:=D) (O:=O) (2*u+1) (fun i hi =>
      absent hi (near i hi) (nested_pair (by have := near i hi; omega)))
    apply le_trans _ mapped
    apply sum_le_sum
    intro i hi
    exact binomial_monotone n i (i+(2*u+1)) (by omega) (by have := near i hi; omega)
  · push_neg at near
    obtain ⟨i,hi,close⟩ := near
    let E := D.filter (fun j => u ≤ j)
    let P := D.filter (fun j => ¬ u ≤ j)
    have ie : i ∈ E := mem_filter.mpr ⟨hi,by omega⟩
    have edge {j} (hj : j ∈ E) : j+1 ∈ O := by
      obtain ⟨member,high⟩ := mem_filter.mp hj
      have less := notTop member
      exact absent member (by omega) (consecutive_pair high (by omega))
    have rise {j} (hj : j ∈ E) : w j ≤ w (j+1) := by
      have less := notTop (mem_filter.mp hj).1
      exact binomial_monotone n j (j+1) (by omega) (by omega)
    have slack := large_gap (i:=i) big (by omega) (by have := notTop hi; omega)
    have cost := (special_sum w ie (fun _ h => rise h) slack).trans
      (shift_cost w (D:=E) 1 (fun _ h => edge h))
    have low : totalWeight w P ≤ ballSum n u := by
      change (∑ j ∈ P, w j) ≤ ∑ j ∈ range u, w j
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact mem_range.mpr (by have := (mem_filter.mp hj).2; omega)
      · intro j _ _; omega
    have id := sum_filter_add_sum_filter_not (s:=D) (p:=(u ≤ ·)) (f:=w)
    change totalWeight w E + totalWeight w P = totalWeight w D at id
    apply pay
    omega

end Green51RadialBoundary

#print axioms Green51RadialBoundary.terminal_pair
