import Green39SampledHoleMeans

/-! # A uniform finite hole estimate when the group order is at least k squared -/

open Finset Real Green39IndependentSliceProbability Green39SampledCentreMaps Green39SampledHoleMeans
open scoped Classical Pointwise

namespace Green39SampledCentreFloor

noncomputable def survival (c h k : ℕ) : ℝ :=
  exp (-(k*h+(k:ℝ)*(k-1)*c)/(k^2-k-h-k*(2*c) : ℝ))

theorem mean_floor {G : Type*} [Fintype G] [AddCommGroup G] {c : ℕ} (F : Fin c → G ≃ G)
    {h k : ℕ} (hp : 0<h) (space : k+h+k*(2*c)<k^2) (order : k^2≤Fintype.card G) :
    (1-(c:ℝ)/h)*survival c h k ≤ meanHoles F k/Fintype.card G := by
  classical
  have hk : 1≤k := by
    cases k with
    | zero => simp at space
    | succ j => omega
  have kn : (1:ℝ)≤k := by exact_mod_cast hk
  have q : (k:ℝ)+h+k*(2*c)<k^2 := by exact_mod_cast space
  have p : (k:ℝ)^2≤Fintype.card G := by exact_mod_cast order
  have pos : 0 < (k:ℝ)^2-k-h-k*(2*c) := by linarith
  have weight := exp_pos (-(k*h+(k:ℝ)*(k-1)*c)/(k^2-k-h-k*(2*c) : ℝ))
  have hit (x : G) (hx : x∈regular F h) : survival c h k ≤ chance (fun A => x∉A+images F A) k := by
    have le : (loops F x).card ≤ h := (mem_filter.mp hx).2
    have le' : ((loops F x).card:ℝ)≤h := by exact_mod_cast le
    have enough : k+(loops F x).card+k*(2*c)<Fintype.card G := by omega
    refine le_trans (Real.exp_le_exp.mpr ?_) (finite_miss F x k enough)
    rw [neg_div,neg_div,neg_le_neg_iff]
    have hpos : 0 ≤ k*((loops F x).card:ℝ)+(k:ℝ)*(k-1)*c :=
      add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr kn)) (Nat.cast_nonneg _))
    calc
      _ ≤ (k*((loops F x).card:ℝ)+(k:ℝ)*(k-1)*c)/((k:ℝ)^2-k-h-k*(2*c)) :=
        div_le_div_of_nonneg_left hpos pos (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_right (by gcongr) pos.le
  have budget : (regular F h).card * survival c h k ≤ meanHoles F k := calc
    _ = ∑ _x ∈ regular F h, survival c h k := by simp
    _ ≤ ∑ x ∈ regular F h, chance (fun A => x∉A+images F A) k := sum_le_sum hit
    _ ≤ ∑ x : G, chance (fun A => x∉A+images F A) k :=
      sum_le_univ_sum_of_nonneg (fun _ => by unfold chance; positivity)
    _ = _ := (mean_as_sum F k).symm
  calc
    _ ≤ ((regular F h).card:ℝ)/Fintype.card G*survival c h k :=
      mul_le_mul_of_nonneg_right (regular_fraction F hp) weight.le
    _ = (regular F h).card*survival c h k/Fintype.card G := by ring
    _ ≤ _ := div_le_div_of_nonneg_right budget (Nat.cast_nonneg _)

#print axioms mean_floor

end Green39SampledCentreFloor
