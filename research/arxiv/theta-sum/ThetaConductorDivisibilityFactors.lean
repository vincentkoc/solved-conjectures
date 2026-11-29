import ThetaConductorDivisibilityMean

/-! Local prime factors of the conductor model as signed indicators of divisibility and square divisibility. -/
namespace Arxiv.«2501.03234».ThetaConductorDivisibilityFactors
open Finset Filter Real ThetaConductorFactorProduct ThetaRamificationRatio ThetaOddPrimorialModel
open ThetaPrimitiveConductorCount ThetaConductorDivisibilityMean
noncomputable section

def localWeight (t : OddPrime) (n : ℕ) := if t.val^2∣n then ratio t else if t.val∣n then minimum t else 1
def first (t : OddPrime) := minimum t-1
def second (t : OddPrime) := ratio t*(1-factor t.val)
def expected (t : OddPrime) := 1+first t/(t.val:ℝ)+second t/(t.val:ℝ)^2

theorem bounds (t : OddPrime) (n : ℕ) : 0≤localWeight t n ∧ localWeight t n≤1 := by
  unfold localWeight;split_ifs
  · exact ⟨(ratio_bounds t).1.le,(ratio_bounds t).2⟩
  · exact ThetaConductorLowerEnvelope.local_bounds t
  · exact ⟨zero_le_one,le_rfl⟩

theorem expansion (t : OddPrime) (n : ℕ) : localWeight t n=
    1+first t*indicator t.val n+second t*indicator (t.val^2) n := by
  by_cases h : t.val^2∣n
  · have d : t.val∣n := (dvd_pow_self _ (by decide : 2≠0)).trans h
    simp [localWeight,indicator,first,second,h,d,minimum];ring
  · by_cases d : t.val∣n <;> simp [localWeight,indicator,first,second,h,d]

theorem at_divisor {n : ℕ} (hn : n≠0) (t : OddPrime) (d : t.val∣n) :
    localWeight t n=ratio t*ThetaExactPrimitivePopulation.localFactor n t.val := by
  have h := (t.property.1.dvd_iff_one_le_factorization hn).mp d
  simp only [localWeight,t.property.1.pow_dvd_iff_le_factorization hn]
  by_cases e : n.factorization t.val=1
  · simp [e,d,ThetaExactPrimitivePopulation.localFactor,minimum]
  · simp [show 2≤n.factorization t.val by omega,ThetaExactPrimitivePopulation.localFactor,e]

theorem alternative (t : OddPrime) : expected t=
    1-1/(t.val:ℝ)+ratio t*(1/(t.val:ℝ)-1/((t.val:ℝ)^2*(t.val-1:ℝ))) := by
  have h₀ : (0:ℝ)<t.val := Nat.cast_pos.mpr t.property.1.pos
  have h₁ : (1:ℝ)<t.val := Nat.one_lt_cast.mpr t.property.1.one_lt
  unfold expected first second minimum factor
  field_simp [(sub_pos.mpr h₁).ne'];ring

theorem ratio_loss (t : OddPrime) : 1-ratio t≤12/(t.val:ℝ)^2 := by
  let H := ThetaLocalConductorFactor.factor t.val
  have ⟨B,L⟩ := ThetaMixedEulerProduct.ram_bounds t
  have hH : 1≤H := B.trans L
  have h := (ThetaConductorFactorProduct.bounds (show 3≤(t.val:ℝ) by exact_mod_cast t.property.2)).2
  change H-1≤12/(t.val:ℝ)^2 at h
  have E : (1-ratio t)*H=H-ThetaRamifiedEulerFactors.ramValue t^2 := by
    change (1-ThetaRamifiedEulerFactors.ramValue t^2/H)*H=_
    rw [sub_mul,one_mul,div_mul_cancel₀ _ (zero_lt_one.trans_le hH).ne']
  have V := mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr (ratio_bounds t).2)
  linarith only [E,h,B,V]

theorem deficit (t : OddPrime) (n : ℕ) : 1-localWeight t n≤16/(t.val:ℝ)^2 := by
  have h₁ : (1:ℝ)<t.val := Nat.one_lt_cast.mpr t.property.1.one_lt
  have h₃ : (3:ℝ)≤t.val := by exact_mod_cast t.property.2
  have g := ratio_loss t
  have pos : 0<(t.val:ℝ)^2 := by positivity
  have v : 1/((t.val:ℝ)-1)^2≤4/(t.val:ℝ)^2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr h₁)) pos]
    nlinarith only [h₃,sq_nonneg ((t.val:ℝ)-2)]
  have a := (factor_bounds t.property.2).2
  have e := mul_le_of_le_one_left (sub_nonneg.mpr a) (ratio_bounds t).2
  change ratio t*(1-factor t.val)≤1-factor t.val at e
  have f : 1-factor t.val≤4/(t.val:ℝ)^2 := by simpa only [factor,sub_sub_cancel] using v
  have four : 0≤4/(t.val:ℝ)^2 := by positivity
  simp only [div_eq_mul_inv] at g f four ⊢
  unfold localWeight
  split_ifs
  · linarith only [g,four]
  · dsimp only [minimum]
    linarith only [g,e,f]
  · linarith only [four]

#print axioms expansion
#print axioms at_divisor
#print axioms alternative
#print axioms deficit
end
end Arxiv.«2501.03234».ThetaConductorDivisibilityFactors
