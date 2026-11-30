import Green51SliceSumsetEnergyMean
import Green51DiluteThinningSpectrum

/-! # A lower-tail bound for the least density at fixed subsample size -/

open scoped Pointwise

open Green51BalancedOmissions
open Finset Filter Topology Real Green53BasisHoles Green51UniformSliceSpectrum Green51SlicePoissonHistogram
namespace Green51ThinnedSumsetInterval
open scoped Classical Pointwise

theorem event_average {V : Type*} [Fintype V] (P : V→Prop) [DecidablePred P] (g : V→ℝ) (a : ℝ)
    (pt : ∀ x,(if P x then (1:ℝ) else 0)*a≤g x) : event_mean P*a≤finite_mean g := by
  unfold event_mean finite_mean
  rw [div_mul_eq_mul_div,Finset.sum_mul]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => by by_cases h : P x <;> simpa [h] using pt x) (by positivity)

noncomputable def small_thinnings (n s t : ℕ) (ε : ℝ) := (slice n s).filter fun A =>
  ∃ B⊆A,B.card=t ∧ ((B+B).card:ℝ)/(2:ℝ)^n≤ε

theorem small_thinning_tail {n s : ℕ} (t : ℕ) (room : s≤2^n) (large : 4≤ s) {ε : ℝ} (ep : 0≤ε) :
    ((small_thinnings n s t ε).card:ℝ)/((2^n).choose s:ℝ)*(t:ℝ)^4≤ε*(3*(2:ℝ)^n*s^2+(s:ℝ)^4) := by
  let N := (2:ℝ)^n
  let P (A : Finset (Cube n)) := ∃ B⊆A,B.card=t ∧ ((B+B).card:ℝ)/N≤ε
  have np : 0<N := by dsimp [N];positivity
  have pt (A : ↥(slice n s)) : (if P A.val then (1:ℝ) else 0)*(t:ℝ)^4 ≤ ε*N*(ordered_energy A.val:ℝ) := by
    split_ifs with h
    · obtain ⟨B,ba,bt,low⟩ := h
      have bound : (t:ℝ)^4≤((B+B).card:ℝ)*ordered_energy A.val := by rw [←bt];exact_mod_cast subsample_energy ba
      simp only [one_mul]
      exact bound.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ np).mp low) (by positivity))
    · simp only [zero_mul];positivity
  have h := event_average (fun A : ↥(slice n s) => P A.val) _ _ pt
  have rate := slice_event_mean (n:=n) (s:=s) P
  rw [show Fintype.card (Cube n)=2^n by simp [Cube,Fintype.card_pi]] at rate
  rw [rate] at h
  have avg : finite_mean (fun A : ↥(slice n s) => ε*N*(ordered_energy A.val:ℝ))=
       ε*N*finite_mean (fun A : ↥(slice n s) => (ordered_energy A.val:ℝ)) := by
    unfold finite_mean
    rw [←mul_sum,mul_div_assoc]
  rw [avg] at h
  have data := mul_le_mul_of_nonneg_left (energy_mean room large) (show 0≤ε*N by positivity)
  calc _ ≤ ε*N*finite_mean (fun A : ↥(slice n s) => (ordered_energy A.val:ℝ)) := h
       _ ≤ ε*N*(3*(s:ℝ)^2+(s:ℝ)^4/N) := data
       _ = _ := by dsimp [N];field_simp <;> ring

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.event_average
#print axioms Green51ThinnedSumsetInterval.small_thinnings
#print axioms Green51ThinnedSumsetInterval.small_thinning_tail
