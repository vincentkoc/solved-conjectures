import DiophantineGeometricBounds
import DiophantineBranchCutoff

/-! # The logarithmic counting constant for all integer third entries -/

open Finset Filter
open scoped Topology
namespace DiophantineTuple.RegularDescent

/-- Each branch contributes log N / log L entries, with an error bounded independently
of both the cutoff and the seed in the finite seed set. -/
theorem branch_discrepancy {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hr : IsSquare (a*b+1)) :
    ∃ C : ℝ, ∀ e ∈ seeds a b, ∀ N : ℕ, b < N →
      |(indexAt (b:=b) ha e N : ℝ)*Real.log (multiplier a b) - Real.log N| ≤ C := by
  classical
  have hb := ha.trans_le hab
  obtain ⟨A,B,hA,_,hB,H⟩ := branch_envelope ha hb hr
  let L := multiplier a b
  have hL : 0 < L := zero_lt_one.trans (multiplier_gt_one ha hb)
  refine ⟨max (Real.log ((b:ℝ)+B)) (Real.log L-Real.log A),?_⟩
  intro e he N hN
  obtain ⟨heB,hc⟩ := mem_filter.mp (show e ∈ seeds a b from he)
  have heb : e ≤ b := by have := mem_range.mp heB; omega
  let x := fun i : ℕ => (regularExtension a b)^[i] e
  let m := indexAt (b:=b) ha e N
  have hN0 : (0:ℝ) < N := by exact_mod_cast hb.trans hN
  have hm : 0 < m := (threshold_spec (b:=b) ha e N 0).mp (by simpa using heb.trans_lt hN)
  have hle : N ≤ x m := le_of_not_gt (fun h => (Nat.lt_irrefl m) ((threshold_spec ha e N m).mp h))
  have hlt : x (m-1) < N := (threshold_spec ha e N _).mpr (by omega)
  have hleR : (N:ℝ) ≤ (x m : ℝ) := by exact_mod_cast hle
  have hltR : (x (m-1):ℝ)+1 ≤ N := by exact_mod_cast hlt
  have eB0 : 0 < (e:ℝ)+B := by have := (Nat.cast_nonneg e : 0≤(e:ℝ)); linarith
  have eB : (e:ℝ)+B ≤ (b:ℝ)+B := add_le_add_left (show (e:ℝ) ≤ b by exact_mod_cast heb) B
  have up : (N:ℝ) ≤ ((e:ℝ)+B)*L^m := by
    have hi : (x m:ℝ)+1 ≤ ((e:ℝ)+B)*L^m := (H e hc m).2
    linarith
  have lo : A*L^(m-1) ≤ (N:ℝ) := ((H e hc (m-1)).1).trans hltR
  have u := Real.log_le_log hN0 up
  have l := Real.log_le_log (mul_pos hA (pow_pos hL _)) lo
  rw [Real.log_mul eB0.ne' (pow_pos hL _).ne',Real.log_pow] at u
  rw [Real.log_mul hA.ne' (pow_pos hL _).ne',Real.log_pow] at l
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at l
  have heLog := Real.log_le_log eB0 eB
  change |(m:ℝ)*Real.log L-Real.log N| ≤ _
  apply abs_le.mpr
  constructor
  · have hC := le_max_left (Real.log ((b:ℝ)+B)) (Real.log L-Real.log A)
    linarith
  · have hC := le_max_right (Real.log ((b:ℝ)+B)) (Real.log L-Real.log A)
    linarith

/-- The bounded remainder is stronger than the leading asymptotic. -/
theorem count_discrepancy {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hr : IsSquare (a*b+1)) :
    ∃ C : ℝ, ∀ N : ℕ, b < N →
      |((entries a b N).card:ℝ)*Real.log (multiplier a b) -
        ((seeds a b).card:ℝ)*Real.log N| ≤ C := by
  obtain ⟨C,hC⟩ := branch_discrepancy ha hab hr
  refine ⟨((seeds a b).card:ℝ)*C,?_⟩
  intro N hN
  rw [full_count ha hab hr,Nat.cast_sum,Finset.sum_mul]
  have he : ∑ _e ∈ seeds a b, Real.log N = ((seeds a b).card:ℝ)*Real.log N := by simp
  rw [← he,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ e ∈ seeds a b, |(indexAt (b:=b) ha e N:ℝ)*Real.log (multiplier a b)-Real.log N| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _e ∈ seeds a b, C := Finset.sum_le_sum (fun e he => hC e he N hN)
    _ = _ := by simp

end DiophantineTuple.RegularDescent
#print axioms DiophantineTuple.RegularDescent.branch_discrepancy
#print axioms DiophantineTuple.RegularDescent.count_discrepancy
