import Green86OccupancyBlocks

/-! Choose one grid point controlling every cell from an exponential moment. -/

namespace Green86OccupancyTails

open Finset Green86OccupancyBlocks

variable {X ι J : Type*} [DecidableEq X]

def load (C : ι → Finset (Finset X)) (I : Finset ι) (x : X) : ℕ :=
  (I.filter (fun i => hit (C i) x)).card

theorem weight_eq (C : ι → Finset (Finset X)) (v : ℝ) (I : Finset ι) (x : X) :
    weight C v I x=(1+v)^load C I x := by
  classical
  unfold weight load
  calc
    _ = ∏ i ∈ I, (if hit (C i) x then (1+v) else 1) := by
      apply prod_congr rfl; intro i _; split <;> simp_all
    _ = _ := by rw [←prod_filter]; simp

theorem tail (C : J → ι → Finset (Finset X)) (I : Finset ι) (P : Finset X) (labels : Finset J)
    {v : ℝ} (hv : 0 ≤ v) (T : ℕ)
    (moment : ∀ j ∈ labels, ∑ x ∈ P, weight (C j) v I x ≤ 2*P.card) :
    ((P.filter (fun x => ∃ j ∈ labels, T ≤ load (C j) I x)).card:ℝ)*(1+v)^T ≤
      2*labels.card*P.card := by
  classical
  let bad := P.filter (fun x => ∃ j ∈ labels, T ≤ load (C j) I x)
  have point (x : X) (hx : x∈bad) : (1+v)^T ≤ ∑ j ∈ labels, weight (C j) v I x := by
    obtain ⟨j,hj,high⟩ := (mem_filter.mp hx).2
    apply (pow_le_pow_right₀ (by linarith : 1 ≤ 1+v) high).trans
    rw [←weight_eq]
    exact single_le_sum (fun j _ => weight_nonneg (C j) hv I x) hj
  calc
    (bad.card:ℝ)*(1+v)^T = ∑ _ ∈ bad, (1+v)^T := by simp
    _ ≤ ∑ x ∈ bad, ∑ j ∈ labels, weight (C j) v I x := sum_le_sum point
    _ ≤ ∑ x ∈ P, ∑ j ∈ labels, weight (C j) v I x := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      exact fun x _ _ => sum_nonneg (fun j _ => weight_nonneg (C j) hv I x)
    _ = ∑ j ∈ labels, ∑ x ∈ P, weight (C j) v I x := sum_comm
    _ ≤ ∑ _ ∈ labels, 2*(P.card:ℝ) := sum_le_sum moment
    _ = _ := by simp; ring

theorem simultaneous (C : J → ι → Finset (Finset X)) (I : Finset ι) (P : Finset X)
    (labels : Finset J) {v : ℝ} (hv : 0 ≤ v) (T : ℕ) (hP : P.Nonempty)
    (threshold : 2*(labels.card:ℝ)<(1+v)^T)
    (moment : ∀ j ∈ labels, ∑ x ∈ P, weight (C j) v I x ≤ 2*P.card) :
    ∃ x ∈ P, ∀ j ∈ labels, load (C j) I x < T := by
  classical
  by_contra! allBad
  have eq : P.filter (fun x => ∃ j∈labels, T ≤ load (C j) I x)=P :=
    filter_eq_self.mpr allBad
  have mass := tail C I P labels hv T moment
  rw [eq] at mass
  have p : (0:ℝ)<P.card := by exact_mod_cast card_pos.mpr hP
  nlinarith only [mass,mul_pos (sub_pos.mpr threshold) p]

end Green86OccupancyTails

#print axioms Green86OccupancyTails.load
#print axioms Green86OccupancyTails.weight_eq
#print axioms Green86OccupancyTails.tail
#print axioms Green86OccupancyTails.simultaneous
