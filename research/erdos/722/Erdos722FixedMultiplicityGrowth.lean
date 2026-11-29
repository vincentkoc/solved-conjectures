import Erdos722TripleRankPartitionCount
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Cubic growth of the sharp fixed-statistics multiplicity -/
namespace Erdos722.ConjugacyMultiplicity
open Finset Filter
open scoped Topology
noncomputable section

theorem residue_cap (r : Residues) : residueMass r≤10 := by
  have := r.1.isLt
  have := r.2.1.isLt
  have := r.2.2.isLt
  dsimp [residueMass]
  omega

private theorem block_bounds {d c : ℕ} (hc : c≤10) (hd : 10≤d) :
    (d-10)^3≤1296*((d-c)/6+3).choose 3 ∧ 1296*((d-c)/6+3).choose 3≤(d+18)^3 := by
  let q := (d-c)/6
  have lo : d-10≤6*(q+1) := by dsimp [q];omega
  have hi : 6*(q+3)≤d+18 := by dsimp [q];omega
  have product : 1296*(q+3).choose 3=
      (6*(q+1))*(6*(q+2))*(6*(q+3)) := by
    have coeff := Nat.ascFactorial_eq_factorial_mul_choose q 3
    norm_num [Nat.ascFactorial_succ,Nat.ascFactorial_zero,Nat.factorial] at coeff
    calc _ = 216*(6*(q+3).choose 3) := by ring
         _ = _ := by rw [←coeff];ring
  change _≤1296*(q+3).choose 3 ∧ 1296*(q+3).choose 3≤_
  rw [product]
  have three (a : ℕ) : a^3=a*a*a := by ring
  constructor
  · calc _ ≤ (6*(q+1))^3 := Nat.pow_le_pow_left lo 3
         _ ≤ _ := by rw [three];gcongr <;> omega
  · calc _ ≤ (6*(q+3))^3 := by rw [three];gcongr <;> omega
         _ ≤ _ := Nat.pow_le_pow_left hi 3

theorem partition_bounds {d : ℕ} (hd : 10≤d) :
    (d-10)^3≤108*partitionCount d ∧ 108*partitionCount d≤(d+18)^3 := by
  have n : Fintype.card Residues=12 := by decide +kernel
  have count : partitionCount d=∑ r : Residues,((d-residueMass r)/6+3).choose 3 := by
    rw [partition_formula];exact sum_congr rfl fun r _ => if_pos ((residue_cap r).trans hd)
  have low := sum_le_sum (s:=univ) (fun (r : Residues) _ => (block_bounds (residue_cap r) hd).1)
  have high := sum_le_sum (s:=univ) (fun (r : Residues) _ => (block_bounds (residue_cap r) hd).2)
  simp only [sum_const,card_univ,n,smul_eq_mul,←mul_sum,←count] at low high
  omega

theorem multiplicity_bounds {d : ℕ} (hd : 11≤d) :
    (d-11)^3≤108*partitionCount (d-1) ∧ 108*partitionCount (d-1)≤(d+17)^3 := by
  have h := partition_bounds (d:=d-1) (by omega)
  rwa [show d-1-10=d-11 by omega,show d-1+18=d+17 by omega] at h

theorem multiplicity_limit :
    Tendsto (fun d : ℕ => (partitionCount (d-1):ℝ)/(d:ℝ)^3) atTop (𝓝 (1/108 : ℝ)) := by
  have dec (a : ℝ) : Tendsto (fun n : ℕ => a/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat a
  have low : Tendsto (fun n : ℕ => (1-11/(n:ℝ))^3/108) atTop (𝓝 (1/108:ℝ)) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (dec 11)).pow 3 |>.div_const 108
  have high : Tendsto (fun n : ℕ => (1+17/(n:ℝ))^3/108) atTop (𝓝 (1/108:ℝ)) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add (dec 17)).pow 3 |>.div_const 108
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_ge_atTop 11] with n hn
    have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have h : ((n:ℝ)-11)^3≤108*(partitionCount (n-1):ℝ) := by
      have cast : (((n-11:ℕ):ℝ))^3≤108*(partitionCount (n-1):ℝ) := by exact_mod_cast (multiplicity_bounds hn).1
      rwa [Nat.cast_sub hn,Nat.cast_ofNat] at cast
    rw [show 1-11/(n:ℝ)=((n:ℝ)-11)/n by field_simp,div_pow]
    apply (le_div_iff₀ (pow_pos hp 3)).mpr
    field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 11] with n hn
    have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have h : 108*(partitionCount (n-1):ℝ)≤((n:ℝ)+17)^3 := by exact_mod_cast (multiplicity_bounds hn).2
    rw [show 1+17/(n:ℝ)=((n:ℝ)+17)/n by field_simp,div_pow]
    field_simp
    linarith

#print axioms block_bounds
#print axioms partition_bounds
#print axioms multiplicity_limit
end
end Erdos722.ConjugacyMultiplicity
