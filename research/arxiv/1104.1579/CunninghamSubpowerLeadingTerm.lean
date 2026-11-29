import CunninghamMovingClassLimit
import CunninghamPairedEulerConstant

/-! The finite primitive residue classes and the positive normalized Euler
product give the leading coefficient for rough paired Cunningham prefixes. -/
namespace CunninghamChain.PairedFixedDivisor
open Filter Finset Real PrimeModulusSieve PrimeSeedSieve
open scoped Topology Classical
noncomputable section

def pairedCoefficient (n : ℕ) : ℝ :=
  ((primitiveClasses (n+1) (cleanCut n)).card:ℝ) /
    (smallModulus (n+1) (cleanCut n)).totient * pairedEulerLimit n

theorem pairedCoefficient_pos (n : ℕ) : 0 < pairedCoefficient n := by
  exact mul_pos (div_pos (Nat.cast_pos.mpr (card_pos.mpr (primitiveClasses_nonempty ..)))
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr (smallModulus_pos ..)))) (pairedEulerLimit_pos n)

theorem paired_product_limit {z : ℕ → ℕ} (sub : Subpower z) (bv : BombieriVinogradov) (n : ℕ) :
    Tendsto (fun x : ℕ => ((movingSeeds n x (z x)).card:ℝ) / x.primeCounting *
      (mertensProduct (z x))^(2*n)) atTop (𝓝 (pairedCoefficient n)) := by
  let H := cleanCut n
  let W := smallModulus (n+1) H
  have bd := cleanCut_bounds n
  have wp : (W.totient:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.totient_pos.mpr (smallModulus_pos ..)) : (0:ℝ)<W.totient).ne'
  have h := ((paired_local_limit sub bv n H bd.2.2.2 bd.2.1 bd.2.2.1).div_const
    (W.totient:ℝ)).mul ((pairedEulerLimit_spec n).comp sub.1)
  apply h.congr'
  filter_upwards [sub.1.eventually_ge_atTop H,Nat.tendsto_primeCounting.eventually_gt_atTop 0] with x hz px
  have pos := (by norm_num : (0:ℝ)<1/2).trans_le (tailMass_lower n (z x))
  change 0 < partialDensity H (max H (z x)) (blocked n) * (mertensProduct (max H (z x)))^(2*n) at pos
  rw [max_eq_right hz] at pos
  have vp := (pos_of_mul_pos_left pos (pow_pos (mertens_pos _) _).le).ne'
  have pp : (x.primeCounting:ℝ) ≠ 0 := (Nat.cast_pos.mpr px).ne'
  change _ / ((x.primeCounting:ℝ)/W.totient * partialDensity H (z x) (blocked n)) / W.totient *
    (partialDensity H (max H (z x)) (blocked n) * (mertensProduct (max H (z x)))^(2*n)) = _
  rw [max_eq_right hz]
  field_simp [wp,vp,pp]

#print axioms pairedCoefficient_pos
#print axioms paired_product_limit
end
end CunninghamChain.PairedFixedDivisor
