import Erdos722CriticalOverlapPuncture
import Erdos722CanonicalRefinementTail

/-! # The converse for the actual word designs, including the critical overlap -/
namespace Erdos722.BlockRefinements.Model
open Finset Erdos722.RefinementPacking
noncomputable section
variable {V : Type*} [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

def pool := M.master.biUnion fun P => P.powersetCard k

theorem pool_card : M.pool.card=M.master.card*m.choose k :=
  union_shadow_card M.design M.order _ (subset_refl _)

theorem blocks_in_pool (w : M.Word) : M.blocks w⊆M.pool := by
  intro C hc
  obtain ⟨P,hp,hC⟩ := mem_biUnion.mp hc
  exact mem_biUnion.mpr ⟨P,hp,mem_powersetCard.mpr ((M.layers_local w hp).1 C hC)⟩

theorem density_identity (km : k≤m) :
    (M.pool.card:ℝ)*M.fraction=(M.master.card:ℝ)*M.pattern.card := by
  rw [M.pool_card,Nat.cast_mul,fraction]
  have c : (m.choose k:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos km).ne'
  field_simp

/-- Below the critical overlap, the constant bound is independent of the number of carriers. -/
theorem below_critical (W : Finset M.Word) {θ : ℝ} (km : k≤m) (master : 0<M.master.card)
    (b : 0<M.pattern.card) (lt : θ<M.fraction) (θle : θ≤1)
    (cap : ∀ u∈W,∀ w∈W,u≠w → ((M.blocks u∩M.blocks w).card:ℝ)≤θ*((M.master.card:ℝ)*M.pattern.card)) :
    (W.card:ℝ)≤(1-θ)/(M.fraction-θ) := by
  classical
  by_cases hw : W.Nonempty
  · let N := M.master.card*M.pattern.card
    have cap' : ∀ u∈W,∀ w∈W,u≠w → ((M.blocks u∩M.blocks w).card:ℝ)≤θ*(N:ℝ) := by simpa [N] using cap
    have h := real_overlap_bound W hw M.pool M.blocks (fun w _ => M.blocks_in_pool w) (fun w _ => M.size w) cap'
    have posN : 0<(N:ℝ) := by exact_mod_cast Nat.mul_pos master b
    have posU : 0<(M.pool.card:ℝ) := by rw [M.pool_card,Nat.cast_mul]; exact mul_pos (by exact_mod_cast master) (by exact_mod_cast Nat.choose_pos km)
    have id : (M.pool.card:ℝ)*M.fraction=N := by simpa [N] using M.density_identity km
    rw [le_div_iff₀ (sub_pos.mpr lt)]
    apply le_of_mul_le_mul_right (a:=(M.pool.card:ℝ)*N) _ (mul_pos posU posN)
    calc (W.card:ℝ)*(M.fraction-θ)*(M.pool.card*N)
          = W.card*((M.pool.card*M.fraction)*(N:ℝ)-M.pool.card*(θ*N)) := by ring
         _ ≤ _ := by rw [id];change (W.card:ℝ)*((N:ℝ)^2-M.pool.card*(θ*N))≤M.pool.card*((N:ℝ)-θ*N) at h;nlinarith only [h]
  · simp [not_nonempty_iff_eq_empty.mp hw,div_nonneg (sub_nonneg.mpr θle) (sub_nonneg.mpr lt.le)]

/-- At equality, puncturing one occupied block bounds every separated family linearly in the pool size. -/
theorem at_critical (W : Finset M.Word) (km : k≤m) (master : 0<M.master.card) (b : 0<M.pattern.card)
    (proper : M.pattern.card<m.choose k)
    (cap : ∀ u∈W,∀ w∈W,u≠w → ((M.blocks u∩M.blocks w).card:ℝ)≤M.fraction*((M.master.card:ℝ)*M.pattern.card)) :
    (W.card:ℝ)*(1-M.fraction)≤(M.pool.card:ℝ)-1 := by
  classical
  let N := M.master.card*M.pattern.card
  have small : N<M.pool.card := by rw [M.pool_card];exact Nat.mul_lt_mul_of_pos_left proper master
  have un : 0<(M.pool.card:ℝ) := by exact_mod_cast (Nat.zero_le N).trans_lt small
  have id : (M.pool.card:ℝ)*M.fraction=N := by simpa [N] using M.density_identity km
  have eq : M.fraction*((M.master.card:ℝ)*M.pattern.card)=(N:ℝ)^2/M.pool.card := by
    rw [eq_div_iff un.ne',←Nat.cast_mul,show M.master.card*M.pattern.card=N from rfl]
    calc M.fraction*(N:ℝ)*M.pool.card = (M.pool.card*M.fraction)*(N:ℝ) := by ring
         _ = _ := by rw [id];ring
  have bound := critical_packing W M.pool M.blocks small (Nat.mul_pos master b) (fun w _ => M.blocks_in_pool w)
    (fun w _ => M.size w) (fun u hu w hw ne => (cap u hu w hw ne).trans_eq eq)
  apply le_of_mul_le_mul_right (a:=(M.pool.card:ℝ)) _ un
  calc (W.card:ℝ)*(1-M.fraction)*M.pool.card = W.card*(M.pool.card-M.pool.card*M.fraction) := by ring
       _ ≤ _ := by rw [id];nlinarith only [bound]

#print axioms below_critical
#print axioms at_critical
end
end Erdos722.BlockRefinements.Model
