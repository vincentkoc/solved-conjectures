import Erdos478CentralValuationBudget
import Erdos478CriticalFareyPrimeDensity

/-! # A common depth cutoff for a prescribed, possibly oscillating, loss schedule -/
namespace Erdos478.CentralWindows
open Finset
open scoped Classical
noncomputable section
open Real Filter Topology
def admissible (j : ℕ) (B : ℕ → ℕ) (p H : ℕ) := (B p:ℝ)^2*(H:ℝ)^(j+2)*EndWindows.logDepth H≤p

def bad (j : ℕ) (B : ℕ → ℕ) (p : ℕ) := ∃ H : ℕ,2≤H ∧ H≤middle p ∧ admissible j B p H ∧
  (H:ℝ)≤(LogFarey.tailLevel B p:ℝ)*(H:ℝ)^j*(loss p H:ℝ)

def cap (j b X : ℕ) := Nat.findGreatest (fun h : ℕ => (b:ℝ)^2*(h:ℝ)^(j+2)*EndWindows.logDepth h≤X) X

theorem tail_mono (B : ℕ → ℕ) : Monotone (LogFarey.tailLevel B) := by
  intro p q le
  obtain ⟨k,hk,eq⟩ := Nat.sInf_mem (show (B '' Set.Ici q.sqrt).Nonempty from ⟨_,q.sqrt,Set.mem_Ici.mpr le_rfl,rfl⟩)
  change sInf (B '' Set.Ici p.sqrt)≤sInf (B '' Set.Ici q.sqrt)
  rw [←eq]
  exact Nat.sInf_le ⟨k,Set.mem_Ici.mpr ((Nat.sqrt_le_sqrt le).trans hk),rfl⟩

theorem cap_le_budget (j b X : ℕ) :
    (b:ℝ)^2*(cap j b X:ℝ)^(j+2)*EndWindows.logDepth (cap j b X)≤X := by
  by_cases z : cap j b X=0
  · simp [z]
  · exact Nat.findGreatest_of_ne_zero (P:=fun h : ℕ => (b:ℝ)^2*(h:ℝ)^(j+2)*EndWindows.logDepth h≤X) rfl z

theorem depth_to_cap {p X H j : ℕ} {B : ℕ → ℕ} (pr : p≤X) (high : sqrt (X:ℝ)≤p) (fit : H≤middle p)
    (adm : admissible j B p H) : H≤cap j (LogFarey.tailLevel B X) X := by
  have hX : H≤X := by unfold middle at fit;omega
  apply Nat.le_findGreatest hX
  apply le_trans _ (adm.trans (Nat.cast_le.mpr pr))
  have le : (LogFarey.tailLevel B X:ℝ)≤B p := by exact_mod_cast LogFarey.tail_level_le high
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) le 2) (by positivity)) (EndWindows.logDepth_pos H).le

#print axioms cap_le_budget
#print axioms depth_to_cap
end
end Erdos478.CentralWindows
