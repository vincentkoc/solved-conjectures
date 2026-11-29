import ThetaMixedEulerProduct

/-! The mixed product differs from the prime-conductor product at the prime divisors alone. -/
namespace Arxiv.«2501.03234».ThetaRamificationRatio
open Finset Filter Real ThetaRamifiedEulerFactors ThetaConductorFactorProduct
open ThetaLocalConductorFactor ThetaPrimeConductorProduct ThetaFinitePhaseApproximation
noncomputable section

def divisors (q : ℕ) : Finset OddPrime := q.primeFactors.subtype (fun p => p.Prime ∧ 3≤p)
theorem mem_divisors {q : ℕ} (hq : q≠0) (t : OddPrime) : t∈divisors q ↔ t.val∣q := by
  simp [divisors,Nat.mem_primeFactors,t.property.1,hq]

def ratio (t : OddPrime) := ramValue t^2/factor t.val
def adjustment (q : ℕ) := ∏ t∈divisors q,ratio t

theorem ratio_bounds (t : OddPrime) : 0<ratio t ∧ ratio t≤1 := by
  have ⟨h,H⟩ := ThetaMixedEulerProduct.ram_bounds t
  have h₀ := zero_lt_one.trans_le h
  exact ⟨div_pos h₀ (h₀.trans_le H),(div_le_one (h₀.trans_le H)).mpr H⟩

theorem finite {q : ℕ} (hq : q≠0) (s : Finset OddPrime) (hs : divisors q⊆s) :
    finiteEnergy q s=blockEnergy s*adjustment q := by
  classical
  have e (t : OddPrime) : localEnergy q t=factor t.val*(if t∈divisors q then ratio t else 1) := by
    simp only [mem_divisors hq]
    by_cases hd : t.val∣q
    · have h := (ThetaMixedEulerProduct.ram_bounds t).1.trans (ThetaMixedEulerProduct.ram_bounds t).2
      simp only [localEnergy,if_pos hd,ratio]
      field_simp [(zero_lt_one.trans_le h).ne']
    · simp [localEnergy,hd]
  simp only [finiteEnergy,e,prod_mul_distrib,blockEnergy,adjustment,Finset.prod_ite_mem,
    inter_eq_right.mpr hs]

theorem original {q : ℕ} (hq : q≠0) :
    ThetaMixedEulerProduct.law q=productValue*adjustment q := by
  have H : Tendsto blockEnergy atTop (nhds productValue) := product.hasProd
  have T : Tendsto (finiteEnergy q) atTop (nhds (ThetaMixedEulerProduct.law q)) :=
    (ThetaMixedEulerProduct.multipliable q).hasProd
  exact tendsto_nhds_unique T ((H.mul_const (adjustment q)).congr' ((eventually_ge_atTop (divisors q)).mono
    (fun s hs => (finite hq s hs).symm)))

#print axioms ratio_bounds
#print axioms original
end
end Arxiv.«2501.03234».ThetaRamificationRatio
