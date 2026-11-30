import CunninghamJonesLargeDivisorLayers
import CunninghamJonesCompositeDegreeBlocks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A power bound for the number of local factors in the selected composite degrees. -/
namespace CunninghamChain.JonesFactorCounting
open Filter Real
open scoped Classical Topology
noncomputable section

def divisorOrderAllowance (k q : ℕ) := ⌊(q:ℝ)^((k:ℝ)⁻¹)⌋₊+1

theorem divisor_allowance_grows {k : ℕ} (kp : 0 < k) : Tendsto (divisorOrderAllowance k) atTop atTop := by
  have p : 0<(k:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast kp)
  have h := (tendsto_rpow_atTop p).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact tendsto_atTop_mono (fun q => Nat.le_succ _) (tendsto_nat_floor_atTop.comp h)

theorem sufficient_prime_product {L : ℕ→ℕ} {q : ℕ} (ok : sufficientOrder L q) :
    q≤(q.sqrt+1)*L q*orderOf (2:ZMod q) := by
  let u := q.sqrt+1
  let v := L q*orderOf (2:ZMod q)
  have qs : q≤u^2 := (Nat.lt_succ_sqrt' q).le
  have qr : q≤v^2 := ok.2.2
  rw [Nat.mul_assoc]
  change q≤u*v
  rcases le_total u v with le|le
  · exact qs.trans (by simpa [sq] using Nat.mul_le_mul_left u le)
  · exact qr.trans (by simpa [sq] using Nat.mul_le_mul_right v le)

def compositeCostExponent (k : ℕ) : ℝ := 1/2+2*(k:ℝ)⁻¹

theorem composite_cost_bound {k j : ℕ} (kp : 0 < k)
    (ok : compositeDegree k (divisorOrderAllowance k) j) :
    ((localFactors j).card:ℝ)+(j.sqrt:ℝ)+2≤12*(j:ℝ)^(compositeCostExponent k) := by
  obtain ⟨m,q,mp,mo,good,small,rfl⟩ := ok
  let j := m*q
  let W := (j:ℝ)^((k:ℝ)⁻¹)
  let S := sqrt (j:ℝ)
  have jp : 1≤j := Nat.mul_pos (by omega) good.1.pos
  have jr : (1:ℝ)≤j := by exact_mod_cast jp
  have jn : 0≤(j:ℝ) := Nat.cast_nonneg _
  have qj : q≤j := Nat.le_mul_of_pos_left q (by omega)
  have pr : 0<(k:ℝ) := by exact_mod_cast kp
  have wp : 1≤W := one_le_rpow jr (inv_nonneg.mpr pr.le)
  have sp : 1≤S := by simpa [S] using Real.sqrt_le_sqrt jr
  have mm : (m:ℝ)≤W := by
    apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) jn pr).mpr
    simpa only [Real.rpow_natCast] using (by exact_mod_cast small.trans qj : (m:ℝ)^k≤(j:ℝ))
  have base : (q:ℝ)^((k:ℝ)⁻¹)≤W := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast qj) (inv_nonneg.mpr pr.le)
  have lr : (divisorOrderAllowance k q:ℝ)≤2*W := by
    unfold divisorOrderAllowance
    push_cast
    linarith [Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg q) ((k:ℝ)⁻¹))]
  have sqrtCap (d : ℕ) (dj : d≤j) : (d.sqrt:ℝ)≤S := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) jn).mpr
    exact_mod_cast (Nat.sqrt_le' d).trans dj
  have sq : (q.sqrt:ℝ)+1≤2*S := by linarith [sqrtCap q qj]
  let r := orderOf (2:ZMod q)
  have le : j/r ≤ m*(q.sqrt+1)*divisorOrderAllowance k q := by
    apply Nat.div_le_of_le_mul
    have h := Nat.mul_le_mul_left m (sufficient_prime_product good)
    simpa [j,r,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  have bound := (large_divisor_factor_count good.1 (mo.mul good.2.1)).trans (Nat.add_le_add_left le (1+m))
  have cb : ((localFactors j).card:ℝ)≤1+m+(m:ℝ)*((q.sqrt:ℝ)+1)*(divisorOrderAllowance k q:ℝ) := by exact_mod_cast bound
  have prod := mul_le_mul (mul_le_mul mm sq (by positivity) (by linarith)) lr (Nat.cast_nonneg _) (by positivity : 0≤W*(2*S))
  have exp : (j:ℝ)^(compositeCostExponent k)=S*W^2 := by
    unfold compositeCostExponent
    rw [Real.rpow_add (by linarith),←Real.sqrt_eq_rpow,mul_comm (2:ℝ),Real.rpow_mul jn]
    simp only [Real.rpow_two,S,W]
  change ((localFactors j).card:ℝ)+(j.sqrt:ℝ)+2≤12*(j:ℝ)^(compositeCostExponent k)
  rw [exp]
  have w2 : 1≤W^2 := one_le_pow₀ wp
  have rest := mul_le_mul sp w2 zero_le_one (by linarith)
  have onlyS := mul_le_mul_of_nonneg_left w2 (by linarith : 0≤S)
  have onlyW := mul_le_mul_of_nonneg_right sp (by nlinarith : 0≤W^2)
  nlinarith only [cb,prod,sqrtCap j le_rfl,mm,wp,w2,rest,onlyS,onlyW,sq_nonneg (W-1)]

#print axioms composite_cost_bound
end
end CunninghamChain.JonesFactorCounting
