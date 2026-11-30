import CunninghamJonesResultantClusters
import CunninghamJonesLocalDiscriminant

/-! Quantitative congestion in the reduction of dyadic factors modulo two. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial Finset
open scoped Polynomial Classical

theorem class_collision {j K e : ℕ} (hj : 0<j) (good : ¬(2:ℤ)^e∣limitDiscriminant j)
    (s : Finset ↥(localFactors j)) (sig : Fin K → ZMod 2)
    (small : ∀ i∈s,i.val.natDegree<K) (same : ∀ i∈s,signature hj K i=sig) :
    (s.card-1)*s.card<e := by
  have nz : integralModel j≠0 := by
    intro z
    have h := integral_shape hj
    simp [z] at h
  have row {i} (mem : i∈s) : 0<(integralFactor hj i).natDegree := by
    rw [(factor_spec hj i).2.1]
    exact (local_properties hj i.property).2.1.natDegree_pos
  have pow := cluster_power_dvd (x:=(2:ℤ_[2])) nz s (integralFactor hj)
    (fun i _ => (factor_spec hj i).2.2) (local_subproduct hj s)
    (fun i hi k hk _ => binary_resultant (factor_spec hj i).2.2 (factor_spec hj k).2.2 (row hi)
      (reduction_equal hj (small i hi) (small k hk) ((same i hi).trans (same k hk).symm)))
  rw [←discr_cast hj] at pow
  by_contra! le
  exact good ((pow_dvd_pow (2:ℤ) le).trans (int_dvd_of_dyadic pow))

theorem small_factor_count {j K e : ℕ} (hj : 0<j) (good : ¬(2:ℤ)^e∣limitDiscriminant j) :
    (univ.filter (fun i : ↥(localFactors j) => i.val.natDegree<K)).card≤2^K*(e.sqrt+1) := by
  let L := univ.filter (fun i : ↥(localFactors j) => i.val.natDegree<K)
  let S (w : Fin K→ZMod 2) := L.filter (signature hj K ·=w)
  have size (w) : (S w).card≤e.sqrt+1 := by
    have data {i} (mem : i∈S w) : i.val.natDegree<K ∧ signature hj K i=w := by
      simpa only [S,L,mem_filter,mem_univ,true_and] using mem
    have bound := class_collision hj good (S w) w (fun i hi => (data hi).1) (fun i hi => (data hi).2)
    have sq : ((S w).card-1)^2≤e := by
      rw [sq]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans bound.le
    have root : (S w).card-1≤e.sqrt := Nat.le_sqrt.mpr (by simpa only [pow_two] using sq)
    omega
  have decomp : L.card=∑ w:Fin K→ZMod 2,(S w).card :=
    card_eq_sum_card_fiberwise (f:=signature hj K) (t:=univ) (fun _ _ => mem_univ _)
  have bound := sum_le_sum (s:=univ) (fun w _ => size w)
  change L.card≤_
  rw [decomp]
  exact bound.trans_eq (by simp)

theorem local_factor_count {j K e : ℕ} (hj : 0<j) (good : ¬(2:ℤ)^e∣limitDiscriminant j) :
    K*(localFactors j).card≤j+1+K*2^K*(e.sqrt+1) := by
  let F := ↥(localFactors j)
  let L := univ.filter (fun i : F => i.val.natDegree<K)
  let H := univ.filter (fun i : F => ¬i.val.natDegree<K)
  have high : K*H.card≤j+1 := by
    have cost := sum_le_sum (s:=H) (f:=fun _ => K) (g:=fun i : F => i.val.natDegree)
      (fun i hi => le_of_not_gt (mem_filter.mp hi).2)
    have total := sum_le_sum_of_subset_of_nonneg (subset_univ H)
      (f:=fun i : F => i.val.natDegree) (fun _ _ _ => Nat.zero_le _)
    simpa [Nat.mul_comm] using
      cost.trans (total.trans (by simpa [F,Finset.sum_attach] using local_degrees hj))
  have parts : L.card+H.card=(localFactors j).card := by
    simpa [L,H,F] using (card_filter_add_card_filter_not (s:=univ) (fun i:F => i.val.natDegree<K))
  rw [←parts,Nat.mul_add]
  have low := Nat.mul_le_mul_left K (small_factor_count (K:=K) hj good)
  change K*L.card≤_ at low
  rw [Nat.mul_assoc]
  omega

#print axioms class_collision
#print axioms small_factor_count
#print axioms local_factor_count
end CunninghamChain.JonesFactorCounting
