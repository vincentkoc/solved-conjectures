import Erdos722CriticalRefinementFamilies

/-! # A critical overlap bound for all Steiner systems supported on the carrier pool -/
namespace Erdos722.BlockRefinements.Model
open Finset Erdos722.RefinementPacking
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

theorem ordinary_size {H : Finset (Finset V)} (design : H.IsBlockDesign t k) :
    H.card=M.master.card*M.pattern.card := by
  let w : M.Word := fun _ => Equiv.refl _
  have e := (design_size design).trans (design_size (M.ordinary w)).symm
  rw [M.size] at e
  exact Nat.eq_of_mul_eq_mul_right (Nat.choose_pos M.order) e

/-- Each member may use different local isomorphism types. Only its actual blocks must lie in the carriers. -/
theorem supported_critical (F : Finset (Finset (Finset V))) (km : k≤m)
    (master : 0<M.master.card) (proper : M.fraction<1)
    (supported : ∀ H∈F,H.IsBlockDesign t k ∧ H⊆M.pool)
    (cap : ∀ H∈F,∀ K∈F,H≠K → ((H∩K).card:ℝ)≤M.fraction*H.card) :
    (F.card:ℝ)*(1-M.fraction)≤(M.pool.card:ℝ)-1 := by
  let N := M.master.card*M.pattern.card
  have pn := Nat.mul_pos master (M.pattern_positive km)
  have pU : 0<(M.pool.card:ℝ) := by
    rw [M.pool_card,Nat.cast_mul];exact mul_pos (by exact_mod_cast master) (by exact_mod_cast Nat.choose_pos km)
  have iden : (M.pool.card:ℝ)*M.fraction=N := by simpa [N] using M.density_identity km
  have sm : (N:ℝ)<M.pool.card := by rw [←iden];exact mul_lt_of_lt_one_right pU proper
  have size (H : Finset (Finset V)) (h : H∈F) : H.card=N := M.ordinary_size (supported H h).1
  have eq : M.fraction*(N:ℝ)=(N:ℝ)^2/M.pool.card := by
    rw [eq_div_iff pU.ne']
    calc M.fraction*(N:ℝ)*M.pool.card = (M.pool.card*M.fraction)*(N:ℝ) := by ring
         _ = _ := by rw [iden];ring
  have bound := critical_packing F M.pool (fun H => H) (by exact_mod_cast sm) pn
    (fun H h => (supported H h).2) size (fun H h K k ne => by
      have a := cap H h K k ne
      rw [size H h,eq] at a
      exact a)
  apply le_of_mul_le_mul_right (a:=(M.pool.card:ℝ)) _ pU
  calc (F.card:ℝ)*(1-M.fraction)*M.pool.card = F.card*(M.pool.card-M.pool.card*M.fraction) := by ring
       _ ≤ _ := by rw [iden];linarith only [bound]

#print axioms ordinary_size
#print axioms supported_critical
end
end Erdos722.BlockRefinements.Model
