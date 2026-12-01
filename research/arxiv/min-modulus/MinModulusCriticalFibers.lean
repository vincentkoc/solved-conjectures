import MinModulusProfileSubspaces
import Mathlib.FieldTheory.Finite.Basic

/-! Exact simultaneous collision probabilities for ordered systems of deviation rows. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08366».CriticalProfiles

open Finset Module

noncomputable def zeroFiber {k n p : ℕ} [Fact p.Prime] (v : Matrix (Fin k) (Fin n) (ZMod p)) :
    Finset (Fin n → ZMod p) := by
  classical exact univ.filter fun x => ∀ i, ∑ j, v i j * x j = 0

theorem fiber_card {k n p : ℕ} [Fact p.Prime] (v : Matrix (Fin k) (Fin n) (ZMod p)) :
    (zeroFiber v).card = p^(n-v.rank) := by
  classical
  let W := LinearMap.ker v.mulVecLin
  have hW : ∀ x : Fin n → ZMod p, x ∈ zeroFiber v ↔ x ∈ W := by
    intro x
    simp only [zeroFiber,mem_filter,mem_univ,true_and]
    change (∀ i, ∑ j, v i j * x j = 0) ↔ v.mulVec x = 0
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  have dim := v.mulVecLin.finrank_range_add_finrank_ker
  change v.rank + finrank (ZMod p) W = finrank (ZMod p) (Fin n → ZMod p) at dim
  simp only [Module.finrank_pi, Fintype.card_fin] at dim
  let e : ↥(zeroFiber v) ≃ W :=
    { toFun := fun x => ⟨x.val,(hW _).mp x.property⟩
      invFun := fun x => ⟨x.val,(hW _).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = Fintype.card W := by simpa using Fintype.card_congr e
    _ = p ^ finrank (ZMod p) W := by rw [Module.card_eq_pow_finrank (K:=ZMod p),ZMod.card]
    _ = _ := by congr 1; omega

theorem fiber_fraction {k n p : ℕ} [Fact p.Prime] (v : Matrix (Fin k) (Fin n) (ZMod p)) :
    ((zeroFiber v).card : ℝ) / (p:ℝ)^n = 1 / (p:ℝ)^v.rank := by
  have h : v.rank ≤ n := by simpa using v.rank_le_card_width
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  rw [fiber_card]
  push_cast
  field_simp
  rw [← pow_add]
  congr 1
  omega

#print axioms Arxiv.«2607.08366».CriticalProfiles.fiber_card
#print axioms Arxiv.«2607.08366».CriticalProfiles.fiber_fraction

end Arxiv.«2607.08366».CriticalProfiles
