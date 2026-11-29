import ThetaPredictionConstantProduct

/-! Rational local factors for the sharp period-budget constant. -/
namespace Arxiv.«2501.03234».ThetaPredictionEulerFactors
open Finset Filter Real ThetaPrimeDivisibleMass ThetaConductorPowerLimits ThetaPrimeConductorProduct
open ThetaConductorModelCutoff ThetaRamificationRatio ThetaConductorFactorProduct
open ThetaPredictionConstantProduct ThetaOddPrimorialModel
noncomputable section

def factor (t : OddPrime) := 1+minimum t/(t.val:ℝ)^2+ratio t/((t.val:ℝ)^2*((t.val:ℝ)^2-1))

theorem two : ∑' e : ℕ,normalized (2^e)=1 := by
  apply (tsum_eq_single 0 ?_).trans
  · simp [normalized,one,const_pos.ne']
  · intro e he
    rcases Nat.exists_eq_succ_of_ne_zero he with ⟨k,rfl⟩
    have no : ¬Odd (2^(k+1):ℕ) := by simp [pow_succ,Nat.odd_mul]
    simp [normalized,cofactor,model,no]

theorem localFactor (t : OddPrime) : ∑' e : ℕ,normalized (t.val^e)=factor t := by
  have hp := Nat.cast_pos (α:=ℝ).mpr t.property.1.pos
  have ho := Nat.one_lt_cast (α:=ℝ).mpr t.property.1.one_lt
  let r := 1/(t.val:ℝ)^2
  have r0 : 0 ≤ r := by dsimp [r];positivity
  have r1 : r < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have hm : model t.val=constant*minimum t := by simpa [level] using realize {t}
  have first : normalized (t.val^1)=minimum t*r := by
    rw [normalized,cofactor,pow_one,hm];dsimp [r];field_simp [const_pos.ne']
  have he (e : ℕ) : normalized (t.val^((e+1)+1))=(ratio t*r^2)*r^e := by
    rw [normalized,cofactor,prime_power_model t (by omega),Nat.cast_pow]
    dsimp only [r]
    rw [show (t.val:ℝ)^((e+1)+1)=(t.val:ℝ)^e*(t.val:ℝ)^2 by ring,one_div_pow,one_div_pow,pow_right_comm (t.val:ℝ) 2 e]
    field_simp [const_pos.ne',hp.ne']
  have H := ((hasSum_geometric_of_lt_one r0 r1).mul_left (ratio t*r^2)).congr_fun he
  have S : Summable (fun e : ℕ => normalized (t.val^(e+1))) :=
    (summable_nat_add_iff 1).mp (by simpa only [Nat.add_assoc] using H.summable)
  rw [tsum_eq_zero_add' (f:=fun e : ℕ => normalized (t.val^e)) S,pow_zero,show normalized 1=1 by simp [normalized,one,const_pos.ne'],
    tsum_eq_zero_add' (f:=fun e : ℕ => normalized (t.val^(e+1))) H.summable,Nat.zero_add,first,H.tsum_eq]
  unfold factor r
  have h : (t.val:ℝ)^2-1 ≠ 0 := by nlinarith
  field_simp;ring

theorem product : HasProd factor (constantSum/constant) := by
  let i : OddPrime → Nat.Primes := fun t => ⟨t.val,t.property.1⟩
  let f := fun p : Nat.Primes => ∑' e : ℕ,normalized (p.val^e)
  have hi : Function.Injective i := fun a b h => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)
  have outside (p : Nat.Primes) (hn : p∉Set.range i) : f p=1 := by
    have no : ¬3 ≤ p.val := fun h => hn ⟨⟨p.val,p.property,h⟩,Subtype.ext rfl⟩
    have a := p.property.two_le
    simpa only [f,show p.val=2 by omega] using two
  have H := (hi.hasProd_iff outside).mpr ThetaPredictionConstantProduct.product
  apply H.congr_fun
  intro t
  exact (localFactor t).symm

#print axioms localFactor
#print axioms product
end
end Arxiv.«2501.03234».ThetaPredictionEulerFactors
