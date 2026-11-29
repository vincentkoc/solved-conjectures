import ThetaConductorDivisibilityFactors

/-! Exact natural mean of every finite collection of local factors with a coprime divisibility constraint. -/
namespace Arxiv.«2501.03234».ThetaFiniteConductorMean
open Finset Filter Topology Real ThetaConductorTailMeanTransfer ThetaConductorFactorProduct
open ThetaConductorDivisibilityFactors ThetaConductorDivisibilityMean
noncomputable section

def sample (m : ℕ) (s : Finset OddPrime) (n : ℕ) := indicator m n*∏ t∈s,localWeight t n
def value (s : Finset OddPrime) := ∏ t∈s,expected t

theorem step {s : Finset OddPrime} {t : OddPrime} (ht : t∉s) {m : ℕ} (hm : m.Coprime t.val) (n : ℕ) :
    sample m (insert t s) n=sample m s n+first t*sample (m*t.val) s n+second t*sample (m*t.val^2) s n := by
  classical
  simp only [sample,prod_insert ht,expansion,←intersection hm,←intersection (hm.pow_right 2)]
  ring

theorem add_scaled (f g h : ℕ → ℝ) (a b : ℝ) (n : ℕ) :
    mean (fun j => f j+a*g j+b*h j) n=mean f n+a*mean g n+b*mean h n := by
  simp only [mean,sum_add_distrib,←mul_sum];ring

theorem original (s : Finset OddPrime) (m : ℕ) (hm : 0 < m) (hc : ∀ t∈s,m.Coprime t.val) :
    Tendsto (mean (sample m s)) atTop (𝓝 ((1/(m:ℝ))*value s)) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [show sample m ∅=indicator m by funext n;simp [sample]]
    simpa only [value,prod_empty,mul_one] using ThetaConductorDivisibilityMean.original hm
  | insert t s ht ih =>
    have hmt := hc t (mem_insert_self ..)
    have cs i (hi : i∈s) := hc i (mem_insert_of_mem hi)
    have cp i (hi : i∈s) : t.val.Coprime i.val :=
      (Nat.coprime_primes t.property.1 i.property.1).mpr (fun e => ht ((Subtype.ext e : t=i) ▸ hi))
    have H := ih m hm cs
    have A := ih (m*t.val) (mul_pos hm t.property.1.pos) (fun i hi => (cs i hi).mul_left (cp i hi))
    have B := ih (m*t.val^2) (mul_pos hm (pow_pos t.property.1.pos _)) (fun i hi => (cs i hi).mul_left ((cp i hi).pow_left 2))
    have M := (H.add (A.const_mul (first t))).add (B.const_mul (second t))
    have e : (1/(m:ℝ))*value s+first t*((1/((m*t.val:ℕ):ℝ))*value s)+
        second t*((1/((m*t.val^2:ℕ):ℝ))*value s)=1/(m:ℝ)*value (insert t s) := by
      simp only [value,prod_insert ht,expected,Nat.cast_mul,Nat.cast_pow,mul_inv_rev,div_eq_mul_inv,inv_pow]
      ring
    rw [←e]
    apply M.congr (fun n => ?_)
    change mean (sample m s) n+first t*mean (sample (m*t.val) s) n+
      second t*mean (sample (m*t.val^2) s) n=mean (sample m (insert t s)) n
    rw [←add_scaled]
    congr 1;funext x;exact (step ht hmt x).symm

#print axioms step
#print axioms original
end
end Arxiv.«2501.03234».ThetaFiniteConductorMean
