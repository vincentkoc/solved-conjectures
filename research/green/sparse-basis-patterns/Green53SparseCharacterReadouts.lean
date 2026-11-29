import Green53WalshLayerExpansion
import Green53CausalLayerCounts

/-! # Balancing sparse polynomials in binary characters -/

open scoped Pointwise

namespace Green53SparseFrameReadings
open Finset Green53Threshold
open scoped Classical
variable {E J : Type*} [Fintype E] [Fintype J] {m : ℕ}

noncomputable def reading (S : E → Finset J) (w : Fin m → E → ℤ) (x : J → F) (i : Fin m) : ℤ :=
  ∑ e, w i e * ∏ h ∈ S e, Green51Hadamard.sign (x h)

theorem group_coordinate (S : E → Finset J) (v : E → J) (hv : ∀ e, v e ∈ S e)
    (w : Fin m → E → ℤ) (x : J → F) (i : Fin m) :
    (∑ j, coeff S v w x i j * Green51Hadamard.sign (x j))=reading S w x i := by
  classical
  unfold coeff reading
  simp_rw [sum_mul]
  have grouped := sum_fiberwise_of_maps_to (s:=(univ : Finset E)) (t:=(univ : Finset J)) (g:=v)
    (fun _ _ => mem_univ _) (fun e => w i e * ∏ h∈S e, Green51Hadamard.sign (x h))
  refine Eq.trans ?_ grouped
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro e he
  have hj : v e=j := (mem_filter.mp he).2
  have hj' : j ∈ S e := hj ▸ hv e
  rw [mul_assoc, mul_comm (∏ h∈(S e).erase j, Green51Hadamard.sign (x h)) _,mul_prod_erase _ (fun h => Green51Hadamard.sign (x h)) hj']

theorem sum_layers (S : E → Finset J) (v : E → J) (col : J → ℕ) (ord : oriented S v col)
    (w : Fin m → E → ℤ) (L : ℕ) (range_ok : ∀ j, col j < L) (x : J → F) (i : Fin m) :
    (∑ l ∈ range L, stageScore col (coeff S v w) x l i)=(reading S w x i:ℝ) := by
  classical
  let f (j : J) := (coeff S v w x i j:ℝ)*spin (x j)
  have stage (l : ℕ) : stageScore col (coeff S v w) x l i=∑ j ∈ layer col l,f j := by
    unfold stageScore weightedScore
    exact sum_coe_sort _ f
  simp_rw [stage]
  rw [show (∑ l ∈ range L, ∑ j ∈ layer col l,f j)=∑ j,f j from
    sum_fiberwise_of_maps_to (s:=univ) (t:=range L) (g:=col) (fun j _ => mem_range.mpr (range_ok j)) f]
  simpa only [f,spin_as_int,Int.cast_sum,Int.cast_mul] using
    congrArg (fun z:ℤ => (z:ℝ)) (group_coordinate S v (fun e => (ord e).1) w x i)

theorem reading_count (S : E → Finset J) (v : E → J) (col : J → ℕ) (ord : oriented S v col)
    (w : Fin m → E → ℤ) (B C L : ℕ) (range_ok : ∀ j, col j < L)
    (fraction : layer_fraction col (coeff S v w) B C) :
    2^Fintype.card J ≤ C^L*
      (univ.filter fun x : J → F => ∀ i, |(reading S w x i:ℝ)| ≤ (L:ℝ)*B).card := by
  classical
  apply (prefix_count col (coeff S v w) B C (coeff_earlier S v col ord w) fraction L).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
  rw [←sum_layers S v col ord w L range_ok x i]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _l∈range L,(B:ℝ) := sum_le_sum fun l hl => (mem_filter.mp hx).2 l (mem_range.mp hl) i
    _ = _ := by simp

theorem balanced_readings (S : E → Finset J) (v : E → J) (col : J → ℕ) (ord : oriented S v col)
    (w : Fin m → E → ℤ) (D L : ℕ) (range_ok : ∀ j, col j < L)
    (load : ∀ i j, ∑ e∈fiber v j, |w i e| ≤ (D:ℤ)) :
    2^Fintype.card J ≤ signDen m D (Fintype.card J)^L*
      (univ.filter fun x : J → F => ∀ i, |(reading S w x i:ℝ)| ≤ (L:ℝ)*signed_bound m D).card :=
  reading_count S v col ord w _ _ L range_ok (fixed_fraction col (coeff S v w) D (coeff_bounded S v w D load))
end Green53SparseFrameReadings

#print axioms Green53SparseFrameReadings.reading
#print axioms Green53SparseFrameReadings.group_coordinate
#print axioms Green53SparseFrameReadings.sum_layers
#print axioms Green53SparseFrameReadings.balanced_readings
#print axioms Green53SparseFrameReadings.reading_count
