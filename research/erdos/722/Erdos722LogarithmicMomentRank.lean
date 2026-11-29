import Erdos722TunableSublinePacking
import Mathlib.Data.Nat.Log

/-! # Choosing the largest integer moment allowed by the quadratic tower -/
namespace Erdos722.BlockRefinements
open Finset Filter Erdos722.RefinementPacking
noncomputable section

def tiltRank (d : ℕ) := Nat.log 2 d-4

theorem tiltRank_bounds {d : ℕ} (hd : 32≤d) :
    1≤tiltRank d ∧ 16*2^(tiltRank d)≤d ∧ d<32*2^(tiltRank d) := by
  have nz : d≠0 := by omega
  have five : 5≤Nat.log 2 d := (Nat.le_log_iff_pow_le Nat.one_lt_two nz).mpr hd
  have eq : Nat.log 2 d=4+tiltRank d := by unfold tiltRank;omega
  have lo := Nat.pow_log_le_self 2 nz
  have hi := Nat.lt_pow_succ_log_self Nat.one_lt_two d
  rw [eq,pow_add] at lo
  rw [eq,show (4+tiltRank d).succ=5+tiltRank d by omega,pow_add] at hi
  exact ⟨by unfold tiltRank;omega,lo,hi⟩

theorem tiltRank_grows : Tendsto tiltRank atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (2^(n+4):ℕ)] with d hd
  have pos : 0<2^(n+4) := pow_pos (by decide) _
  have rank := (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega : d≠0)).mpr hd
  unfold tiltRank;omega

/-- For each tradeoff parameter, both conclusions refer to one family of actual designs. -/
theorem ranked_quadratic_packing (d a : ℕ) (hd : 32≤d) (ha : 1≤a) (ak : a≤tiltRank d) :
    let q : ℕ := 4^d
    let v := q^2+1
    ∃ F : Finset (Finset (Finset (Fin v))),
      (∀ H∈F,H.IsBlockDesign 3 5 ∧ H.card*10=v.choose 3) ∧
      (∃ H∈F,∃ K∈F,H≠K ∧ (1/(((q-2).choose 2:ℕ):ℝ))*H.card<((H∩K).card:ℝ)) ∧
      (∀ H∈F,∀ K∈F,H≠K → ∀ g : Equiv.Perm (Fin v),
        ((H∩relabel g K).card:ℝ)<tiltedOverlap d (tiltRank d) a*H.card) ∧
      2^(16*a*d*q^2)≤F.card := quadratic_tilted_packing d _ a ha ak (tiltRank_bounds hd).2.1

theorem original_cutoff_at_full_rank {d : ℕ} (hd : 32≤d) :
    tiltedOverlap d (tiltRank d) (tiltRank d)=quadraticOverlap d := by
  have h : (tiltRank d:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (tiltRank_bounds hd).1)
  rw [tiltedOverlap,div_self h,one_mul]

#print axioms tiltRank_bounds
#print axioms tiltRank_grows
#print axioms ranked_quadratic_packing
#print axioms original_cutoff_at_full_rank
end
end Erdos722.BlockRefinements
