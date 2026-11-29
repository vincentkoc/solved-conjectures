import Erdos722RefinementWordDesigns
import Erdos722RefinementOverlapTail

/-! # Upper tail of the literal overlap of an independently refined design with any Steiner target -/
namespace Erdos722.BlockRefinements.Model
open Finset Real
noncomputable section
variable {V : Type*} [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

def fraction : ℝ := (M.pattern.card:ℝ) / m.choose k

def contribution (T : Finset (Finset V)) (j : M.master) (g : Equiv.Perm (Fin m)) : ℝ :=
  ((M.table j g ∩ T).card:ℝ)/M.pattern.card

theorem contribution_le_one (T : Finset (Finset V)) (j : M.master) (g : Equiv.Perm (Fin m))
    (b : 0<M.pattern.card) : M.contribution T j g≤1 := by
  have le : (M.table j g ∩ T).card≤M.pattern.card := (card_le_card inter_subset_left).trans (M.table_card j g).le
  rw [contribution,div_le_iff₀ (by exact_mod_cast b : 0<(M.pattern.card:ℝ)),one_mul]
  exact_mod_cast le

theorem contribution_mean {T : Finset (Finset V)} (target : T.IsBlockDesign t k) (j : M.master)
    (b : 0<M.pattern.card) (km : k≤m) :
    (∑ g,M.contribution T j g)≤Fintype.card (Equiv.Perm (Fin m))*M.fraction := by
  have count := local_overlap_bound (carrierEmbedding j.val (M.design.1 _ j.property)) M.order M.inner target
  change (Fintype.card (Fin m)).choose k * (∑ g,(M.table j g ∩ T).card) ≤ _ at count
  rw [Fintype.card_fin] at count
  have c : 0<((m.choose k:ℕ):ℝ) := by exact_mod_cast Nat.choose_pos km
  have pb : 0<(M.pattern.card:ℝ) := by exact_mod_cast b
  simp only [contribution,fraction,←sum_div,←Nat.cast_sum]
  rw [div_le_iff₀ pb]
  have h : (m.choose k:ℝ)*(∑ g,(M.table j g ∩ T).card : ℕ) ≤
      (M.pattern.card:ℝ)*(Fintype.card (Equiv.Perm (Fin m))*M.pattern.card) := by exact_mod_cast count
  field_simp
  nlinarith only [h]

theorem target_tail {T : Finset (Finset V)} (target : T.IsBlockDesign t k) (b : 0<M.pattern.card)
    (km : k≤m) {s θ : ℝ} (hs : 0≤s) (W : Finset M.Word)
    (large : ∀ w∈W,θ*((M.master.card:ℝ)*M.pattern.card)≤(M.blocks w ∩ T).card) :
    (W.card:ℝ)*exp (s*(θ*M.master.card))≤
      (Fintype.card (Equiv.Perm (Fin m))*(1+(exp s-1)*M.fraction))^M.master.card := by
  classical
  have lb (w : M.Word) (hw : w∈W) :
      θ*(Fintype.card M.master:ℝ)≤∑ j,M.contribution T j (w j) := by
    simp only [Fintype.card_coe,contribution,←sum_div,←Nat.cast_sum,←common_blocks]
    rw [le_div_iff₀ (by exact_mod_cast b : 0<(M.pattern.card:ℝ)),mul_assoc]
    exact large w hw
  simpa only [Fintype.card_coe] using Erdos722.RefinementPacking.upper_tail (M.contribution T) hs
    (fun j g => by unfold contribution;positivity) (fun j g => M.contribution_le_one T j g b)
    (fun j => M.contribution_mean target j b km) W lb

#print axioms target_tail
end
end Erdos722.BlockRefinements.Model
