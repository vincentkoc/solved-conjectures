import Erdos722ConjugacyResidueCount
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Quintic growth of the unmarked Steiner point-group spectrum -/
namespace Erdos722.ConjugacyCensus
open Finset Filter FourPoint MaximalMotions MotionNormalizer
open scoped Topology
noncomputable section
attribute [local instance] cubeOrder cubeDec

theorem residue_cap (r : Residues) : residueWeight r≤21 := by
  have := r.1.isLt
  have := r.2.1.isLt
  have := r.2.2.1.isLt
  have := r.2.2.2.1.isLt
  have := r.2.2.2.2.isLt
  dsimp [residueWeight]
  omega

private theorem block_bounds {d c : ℕ} (hc : c≤21) (hd : 21≤d) :
    (d-21)^5≤933120*((d-c)/6+5).choose 5 ∧ 933120*((d-c)/6+5).choose 5≤(d+30)^5 := by
  let q := (d-c)/6
  have lo : d-21≤6*(q+1) := by dsimp [q];omega
  have hi : 6*(q+5)≤d+30 := by dsimp [q];omega
  have product : 933120*(q+5).choose 5=
      (6*(q+1))*(6*(q+2))*(6*(q+3))*(6*(q+4))*(6*(q+5)) := by
    have coeff := Nat.ascFactorial_eq_factorial_mul_choose q 5
    norm_num [Nat.ascFactorial_succ,Nat.ascFactorial_zero,Nat.factorial] at coeff
    calc _ = 7776*(120*(q+5).choose 5) := by ring
         _ = _ := by rw [←coeff];ring
  change _≤933120*(q+5).choose 5 ∧ 933120*(q+5).choose 5≤_
  rw [product]
  have five (a : ℕ) : a^5=a*a*a*a*a := by ring
  constructor
  · calc _ ≤ (6*(q+1))^5 := Nat.pow_le_pow_left lo 5
         _ ≤ _ := by rw [five];gcongr <;> omega
  · calc _ ≤ (6*(q+5))^5 := by rw [five];gcongr <;> omega
         _ ≤ _ := Nat.pow_le_pow_left hi 5

theorem class_bounds {d : ℕ} (hd : 21≤d) :
    (d-21)^5≤1440*Nat.card (Slice d) ∧ 1440*Nat.card (Slice d)≤(d+30)^5 := by
  have n : Fintype.card Residues=648 := by decide +kernel
  have count : Nat.card (Slice d)=∑ r : Residues,((d-residueWeight r)/6+5).choose 5 := by
    rw [class_count];exact sum_congr rfl fun r _ => if_pos ((residue_cap r).trans hd)
  have low := sum_le_sum (s:=univ) (fun (r : Residues) _ => (block_bounds (residue_cap r) hd).1)
  have high := sum_le_sum (s:=univ) (fun (r : Residues) _ => (block_bounds (residue_cap r) hd).2)
  simp only [sum_const,card_univ,n,smul_eq_mul,←mul_sum,←count] at low high
  omega

theorem class_limit :
    Tendsto (fun d : ℕ => (Nat.card (Slice d):ℝ)/(d:ℝ)^5) atTop (𝓝 (1/1440 : ℝ)) := by
  have dec (a : ℝ) : Tendsto (fun n : ℕ => a/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat a
  have low : Tendsto (fun n : ℕ => (1-21/(n:ℝ))^5/1440) atTop (𝓝 (1/1440:ℝ)) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (dec 21)).pow 5 |>.div_const 1440
  have high : Tendsto (fun n : ℕ => (1+30/(n:ℝ))^5/1440) atTop (𝓝 (1/1440:ℝ)) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add (dec 30)).pow 5 |>.div_const 1440
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_ge_atTop 21] with n hn
    have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have h : ((n:ℝ)-21)^5≤1440*(Nat.card (Slice n):ℝ) := by
      have cast : (((n-21:ℕ):ℝ))^5≤1440*(Nat.card (Slice n):ℝ) := by exact_mod_cast (class_bounds hn).1
      rwa [Nat.cast_sub hn,Nat.cast_ofNat] at cast
    rw [show 1-21/(n:ℝ)=((n:ℝ)-21)/n by field_simp,div_pow]
    apply (le_div_iff₀ (pow_pos hp 5)).mpr
    field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 21] with n hn
    have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have h : 1440*(Nat.card (Slice n):ℝ)≤((n:ℝ)+30)^5 := by exact_mod_cast (class_bounds hn).2
    rw [show 1+30/(n:ℝ)=((n:ℝ)+30)/n by field_simp,div_pow]
    field_simp
    linarith

#print axioms block_bounds
#print axioms class_bounds
#print axioms class_limit
end
end Erdos722.ConjugacyCensus
