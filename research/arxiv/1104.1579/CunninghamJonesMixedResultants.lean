import CunninghamJonesRootPartitions
import CunninghamJonesRootProduct

/-! A common partition of the limiting roots bounds the mixed resultant. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial

private theorem mixed_dvd {A B V : ℤ[X]} (a : A.Monic) (b : B.Monic) (n : ℕ)
    (aw : (A+V).natDegree≤n) (av : A.natDegree≤n) (vv : V.natDegree≤n) :
    A.resultant V ∣ (A*B).resultant (A+V) (A*B).natDegree n := by
  rw [a.natDegree_mul b,resultant_mul_left _ _ _ _ aw]
  apply dvd_mul_of_dvd_left
  have reduce := resultant_add_mul_right A V 1 A.natDegree n (by simpa using av) le_rfl
  rw [mul_one,add_comm] at reduce
  rw [reduce]
  let k := n-V.natDegree
  have pad := resultant_add_right_deg A V A.natDegree V.natDegree k le_rfl
  rw [show V.natDegree+k=n by dsimp [k];omega,a.coeff_natDegree,one_pow,one_mul] at pad
  rw [pad]

def crossLoss (j e : ℕ) := e*(j+1)+1

theorem compatible_resultant {j t u e : ℕ} (hj : 0<j) (ot : Odd t) (ou : Odd u)
    (late : crossLoss j e≤t) (large : 2*e≤u) (good : ¬(2:ℤ)^e∣limitDiscriminant j)
    (p : FactorPair t j) (q : FactorPair u j)
    (agree : ∀ z∈(model j).roots,radius e<‖atRoot z p.left‖ ↔ radius e<‖atRoot z q.left‖) :
    ¬(2:ℤ)^(crossLoss j e)∣p.left.resultant q.right := by
  let W := p.left+q.right
  have degP := p.total_degree
  have degQ := q.total_degree
  rw [p.left_monic.natDegree_mul p.right_monic] at degP
  rw [q.left_monic.natDegree_mul q.right_monic] at degQ
  have a : p.left.natDegree≤j+1 := by omega
  have b : q.right.natDegree≤j+1 := by omega
  have cap : W.natDegree≤j+1 := (natDegree_add_le ..).trans (max_le a b)
  have big := resultant_lower (e:=e) hj W cap (fun z hz =>
    (mixed_sum_large hj ou large good p q (model_root hz) (agree z hz)).le)
  intro h
  have d := h.trans (mixed_dvd p.left_monic p.right_monic (j+1) cap a b)
  rw [p.total_degree] at d
  let f := reduction (crossLoss j e)
  have zero : f ((p.left*p.right).resultant W (j+1) (j+1))=0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    exact_mod_cast d
  have eq := scaled_form (j:=j) ot late
  rw [← p.product_eq] at eq
  have dest : f ((limitForm j).resultant W (j+1) (j+1))=0 := by
    rw [← resultant_map_map,← eq,resultant_C_mul_left,resultant_map_map,zero,mul_zero]
  apply big
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp dest

#print axioms compatible_resultant
end CunninghamChain.JonesFactorCounting
