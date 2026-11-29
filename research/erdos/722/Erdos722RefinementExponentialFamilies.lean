import Erdos722PointPermutationCost
import Erdos722PositiveRefinementRate
import Erdos722SeparatedRefinementFamilies

/-! # A positive rate for every sufficiently large master of fixed strength and block size -/
namespace Erdos722.BlockRefinements
open Finset Real Filter Erdos722.RefinementPacking
open scoped Topology
noncomputable section

def threshold (t k m : ℕ) : ℝ := 1 / (m-t).choose (k-t)

theorem Model.pattern_positive {V : Type*} {t k m : ℕ} (M : Model V t k m) (km : k≤m) :
    0<M.pattern.card := by
  have h := design_size M.inner
  rw [Fintype.card_fin] at h
  exact Nat.pos_of_mul_pos_right (h.symm ▸ Nat.choose_pos (M.order.trans km))

theorem Model.fraction_eq {V : Type*} {t k m : ℕ} (M : Model V t k m) (km : k≤m) :
    M.fraction=threshold t k m := by
  have e := design_density M.inner M.order
  rw [Fintype.card_fin] at e
  have c : 0<((m.choose k:ℕ):ℝ) := by exact_mod_cast Nat.choose_pos km
  have d : 0<(((m-t).choose (k-t):ℕ):ℝ) := by exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right km t)
  rw [Model.fraction,threshold,div_eq_div_iff c.ne' d.ne',one_mul]
  exact_mod_cast e

/-- A single rate and order cutoff work for every master and local design with these parameters. -/
theorem exponential_families (t k m : ℕ) (ht : 2≤t) (km : k≤m)
    {θ : ℝ} (above : threshold t k m<θ) (one : θ≤1) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ v : ℕ in atTop,∀ M : Model (Fin v) t k m,
      ∃ F,M.Separated θ F ∧ exp (c*M.master.card)≤F.card := by
  obtain ⟨s,hs,margin⟩ := exists_rate_parameter above
  let B := 1+(exp s-1)*threshold t k m
  have ρ : 0≤threshold t k m := by unfold threshold;positivity
  have pb : 0<B := by dsimp [B];linarith only [mul_nonneg (sub_nonneg.mpr (one_le_exp hs.le)) ρ]
  let c := (s*θ-log B)/2
  have cp : 0<c := by
    have q := (log_lt_iff_lt_exp pb).mpr margin
    dsimp [c];linarith only [q]
  refine ⟨c,cp,?_⟩
  filter_upwards [factorial_negligible (m.choose 2) cp,eventually_ge_atTop t] with v small large M
  have count := pair_cover M.design ht (by simpa using large)
  obtain ⟨F,sep,bound⟩ := M.finite_family hs.le one (M.pattern_positive km) km
  rw [M.fraction_eq km,Fintype.card_fin] at bound
  have cost := small M.master.card (by simpa only [Fintype.card_fin] using count)
  have lower := bound.trans (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg F.card))
  change exp ((s*θ-log B)*M.master.card)≤(F.card:ℝ)*exp (c*M.master.card) at lower
  have eq : (s*θ-log B)*(M.master.card:ℝ)=c*M.master.card+c*M.master.card := by dsimp [c];ring
  rw [eq,exp_add] at lower
  exact ⟨F,sep,le_of_mul_le_mul_right lower (exp_pos _)⟩

#print axioms exponential_families
end
end Erdos722.BlockRefinements
