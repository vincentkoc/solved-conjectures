import Erdos478RetainedCollisionEdges
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Lower-tail estimates for the actual factorial-image deficit after
retaining each canonical index with an arbitrary fixed probability. -/
namespace Erdos478.IndexRestrictions
open Finset
open scoped Classical
noncomputable section

def deficient (p r : ℕ) (J : Finset ℕ) := J.card<(J.image (fun j ↦ j.factorial%p)).card+r

def badSubsets (p r : ℕ) := (Ico 1 p).powerset.filter fun J ↦ deficient p r J

theorem restriction_lower_tail {p H : ℕ} {s : Finset ℕ} (hp : p.Prime) (bound : ∀ k∈s,k≤H)
    (cut : (2*H+2)^(H^2)<p) (r : ℕ) {u z : ℝ} (pu : 0≤u) (lu : u≤1) (pz : 0≤z) (lz : z≤1) :
    (∑ J∈badSubsets p r,subsetWeight (Ico 1 p) J u (1-u))*z^r≤(1-u^2+u^2*z)^(edges s p).card := by
  rw [←factorial_restriction_pgf hp bound cut,sum_mul]
  have pos (J : Finset ℕ) : 0≤subsetWeight (Ico 1 p) J u (1-u) :=
    mul_nonneg (pow_nonneg pu _) (pow_nonneg (sub_nonneg.mpr lu) _)
  apply le_trans (b:=∑ J∈badSubsets p r,subsetWeight (Ico 1 p) J u (1-u)*z^(retainedEdges s p J).card)
  · apply sum_le_sum
    intro J hJ
    have bad : J.card<(J.image (fun j ↦ j.factorial%p)).card+r := (show deficient p r J from (mem_filter.mp hJ).2)
    have h := retained_deficit hp bound cut J
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pz lz (by omega)) (pos J)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun J _ _ ↦ mul_nonneg (pos J) (pow_nonneg pz _))

theorem uniform_marked_tail {p H : ℕ} {s : Finset ℕ} (hp : p.Prime) (bound : ∀ k∈s,k≤H)
    (cut : (2*H+2)^(H^2)<p) (r : ℕ) {z : ℝ} (pz : 0≤z) (lz : z≤1) :
    ((badSubsets p r).card:ℝ)/2^(p-1)*z^r≤((3+z)/4)^(edges s p).card := by
  have tail := restriction_lower_tail hp bound cut r (u:=1/2) (z:=z)
    (by norm_num) (by norm_num) pz lz
  have weights (J : Finset ℕ) (hJ : J∈badSubsets p r) : subsetWeight (Ico 1 p) J (1/2:ℝ) (1-1/2)=(1/2:ℝ)^(p-1) := by
    have le := card_le_card (mem_powerset.mp (mem_filter.mp hJ).1)
    rw [subsetWeight,show (1:ℝ)-1/2=1/2 by norm_num,←pow_add,
      show J.card+((Ico 1 p).card-J.card)=(Ico 1 p).card by omega,Nat.card_Ico]
  rw [sum_congr rfl weights,sum_const,nsmul_eq_mul,show (1:ℝ)-(1/2)^2+(1/2)^2*z=(3+z)/4 by ring] at tail
  simpa only [one_div,inv_pow,div_eq_mul_inv,one_mul] using tail

theorem uniform_bad_fraction {p H : ℕ} {s : Finset ℕ} (hp : p.Prime) (bound : ∀ k∈s,k≤H)
    (cut : (2*H+2)^(H^2)<p) (r : ℕ) :
    ((badSubsets p r).card:ℝ)/2^(p-1)≤2^r*(7/8:ℝ)^(edges s p).card := by
  have tail := uniform_marked_tail hp bound cut r (z:=1/2) (by norm_num) (by norm_num)
  rw [show ((3:ℝ)+1/2)/4=7/8 by norm_num] at tail
  have h := (le_div_iff₀ (by positivity : 0<(1/2:ℝ)^r)).mpr tail
  rw [mul_comm (2^r : ℝ)]
  simpa only [div_eq_mul_inv,one_mul,inv_pow,inv_inv] using h

#print axioms deficient
#print axioms badSubsets
#print axioms restriction_lower_tail
#print axioms uniform_marked_tail
#print axioms uniform_bad_fraction
end
end Erdos478.IndexRestrictions
