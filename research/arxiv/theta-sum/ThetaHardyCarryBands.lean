import ThetaHardyParityDiscrepancy

/-! Exact bands and endpoint rounding for the integer quotient u t / p. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyCarryBands

def start (p u m : ℕ) : ℕ := ⌈(m:ℝ)*p/u⌉₊
def length (p u m : ℕ) := start p u (m+1)-start p u m

lemma start_le {u : ℕ} (hu : 0<u) (p m t : ℕ) :
    start p u m ≤ t ↔ m*p ≤ u*t := by
  unfold start
  rw [Nat.ceil_le,div_le_iff₀ (show (0:ℝ)<u by exact_mod_cast hu),mul_comm (t:ℝ)]
  exact_mod_cast Iff.rfl

lemma step {u : ℕ} (hu : 0<u) (p m : ℕ) : start p u m ≤ start p u (m+1) := by
  rw [start_le hu]
  exact (Nat.mul_le_mul_right p m.le_succ).trans ((start_le hu p (m+1) _).mp le_rfl)

lemma endpoints {u : ℕ} (hu : 0<u) (p : ℕ) : start p u 0=0 ∧ start p u u=p := by
  constructor
  · simp [start]
  · have h : (u:ℝ)≠0 := by exact_mod_cast hu.ne'
    simp [start,mul_div_cancel_left₀ _ h]

lemma quotient {p u m j : ℕ} (hp : 0<p) (hu : 0<u) (hj : j<length p u m) :
    u*(start p u m+j)/p=m := by
  have lo : start p u m ≤ start p u m+j := by omega
  have hi : ¬start p u (m+1) ≤ start p u m+j := by unfold length at hj;omega
  rw [start_le hu] at lo hi
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (Nat.lt_of_not_ge hi)))
    ((Nat.le_div_iff_mul_le hp).mpr lo)

lemma rounding {u : ℕ} (hu : 0<u) (p m : ℕ) :
    |(length p u m : ℝ)-(p:ℝ)/u| ≤ 1 := by
  have H (j : ℕ) : (j:ℝ)*p/u ≤ start p u j ∧ (start p u j:ℝ)<(j:ℝ)*p/u+1 :=
    ⟨Nat.le_ceil _,Nat.ceil_lt_add_one (by positivity)⟩
  obtain ⟨a,b⟩ := H m
  obtain ⟨c,d⟩ := H (m+1)
  rw [length,Nat.cast_sub (step hu _ _)]
  push_cast at c d
  rw [add_mul,one_mul,add_div] at c d
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms quotient
#print axioms rounding
end Arxiv.«2501.03234».ThetaHardyCarryBands
