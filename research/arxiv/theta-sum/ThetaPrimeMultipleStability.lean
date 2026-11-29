import ThetaConductorTailCertificate
import ThetaConductorPowerLimits

/-! Multiplication by a large odd prime perturbs the normalized conductor model uniformly. -/
namespace Arxiv.«2501.03234».ThetaPrimeMultipleStability
open Finset Filter Topology Real ThetaConductorFactorProduct ThetaConductorPowerLimits
open ThetaConductorModelCutoff ThetaConductorDivisibilityFactors ThetaPrimeConductorProduct
open ThetaRamificationRatio ThetaOddConductorAsymptotic ThetaAllConductorEnergy
open ThetaPrimeAmplitudeLimit
noncomputable section

theorem local_eq (u t : OddPrime) (ne : u≠t) (n : ℕ) : localWeight u (n*t.val)=localWeight u n := by
  have c := (Nat.coprime_primes u.property.1 t.property.1).mpr (fun h => ne (Subtype.ext h))
  simp only [localWeight,c.dvd_mul_right,(c.pow_left 2).dvd_mul_right]

theorem local_delta (t : OddPrime) (a b : ℕ) :
    |localWeight t a-localWeight t b|≤16/(t.val:ℝ)^2 := by
  apply abs_le.mpr
  constructor <;> linarith only [deficit t a,deficit t b,(ThetaConductorDivisibilityFactors.bounds t a).2,
    (ThetaConductorDivisibilityFactors.bounds t b).2]

theorem finite_model {n : ℕ} (ho : Odd n) {s : Finset OddPrime} (hs : divisors n⊆s) :
    model n=constant*block s n := by simp only [model,if_pos ho,enlargement s ho,union_eq_left.mpr hs]

theorem perturbation (t : OddPrime) (n : ℕ) :
    |model (n*t.val)-model n|≤16*constant/(t.val:ℝ)^2 := by
  classical
  have htOdd := t.property.1.odd_of_ne_two (by have := t.property.2;omega)
  by_cases ho : Odd n
  · let s := insert t (divisors n∪divisors (n*t.val))
    have a : divisors n⊆s := subset_trans subset_union_left (subset_insert ..)
    have b : divisors (n*t.val)⊆s := subset_trans subset_union_right (subset_insert ..)
    have h : t∈s := mem_insert_self ..
    have T : block s n=localWeight t n*block (s.erase t) n := (mul_prod_erase s _ h).symm
    have U : block s (n*t.val)=localWeight t (n*t.val)*block (s.erase t) (n*t.val) := (mul_prod_erase s _ h).symm
    have eq : block (s.erase t) (n*t.val)=block (s.erase t) n := prod_congr rfl (fun i hi =>
      local_eq i t (ne_of_mem_erase hi) n)
    rw [finite_model (ho.mul htOdd) b,finite_model ho a,T,U,eq,←mul_sub,←sub_mul,abs_mul,
      abs_of_pos const_pos,abs_mul,abs_of_nonneg (block_bounds _ _).1]
    apply (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) (block_bounds _ _).2).trans (local_delta t _ _))
      const_pos.le).trans_eq
    ring
  · have h : ¬Odd (n*t.val) := fun e => ho ((Nat.odd_mul.mp e).1)
    simp only [model,if_neg h,if_neg ho,sub_zero,abs_zero]
    have := const_pos;positivity

theorem uniform {ε : ℝ} (he : 0<ε) : ∀ᶠ p : ℕ in primes,∀ n : ℕ,0<n →
    |((n*p:ℕ):ℝ)^2*energy (n*p)-model n|≤ε := by
  have A := Metric.tendsto_nhds.mp ThetaConductorPowerLimits.all (ε/2) (by positivity)
  obtain ⟨N,H⟩ := eventually_atTop.mp A
  have T := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (16*constant/(ε/2))
  rw [primes,eventually_inf_principal]
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (3:ℕ),T] with p hp h3 hc
  intro hpr n hn
  let t : OddPrime := ⟨p,hpr,h3⟩
  have a := H (n*p) (hp.trans (Nat.le_mul_of_pos_left p hn))
  have pos := Nat.cast_pos (α:=ℝ).mpr hpr.pos
  have one := (Nat.one_le_cast.mpr hpr.one_le : (1:ℝ)≤p)
  have hε : 0<ε/2 := by positivity
  have b : 16*constant/(p:ℝ)^2≤ε/2 := (div_le_iff₀ (sq_pos_of_pos pos)).mpr (by
    have D := (div_le_iff₀ hε).mp hc
    have E := mul_le_mul_of_nonneg_left (show (p:ℝ)≤(p:ℝ)^2 by nlinarith only [one,sq_nonneg ((p:ℝ)-1)]) hε.le
    linarith only [D,E])
  have d := perturbation t n
  change |model (n*p)-model n|≤16*constant/(p:ℝ)^2 at d
  rw [Real.dist_eq,sub_zero] at a
  linarith only [a,b,d,abs_sub_le (((n*p:ℕ):ℝ)^2*energy (n*p)) (model (n*p)) (model n)]

#print axioms perturbation
#print axioms uniform
end
end Arxiv.«2501.03234».ThetaPrimeMultipleStability
