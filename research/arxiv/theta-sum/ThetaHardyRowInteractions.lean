import ThetaHardyInteractionProduct
import ThetaHardyOrbitProduct

/-! The nonlinear error of an individual row uses only prime divisors of its denominator. -/
noncomputable section
open Real Finset
namespace Arxiv.«2501.03234».ThetaHardyRowInteractions
open ThetaProfiniteUnits ThetaHardyPowerFunction ThetaHardyPrimeLinearization
open ThetaHardyMixedPrimeDifferences ThetaHardyUntouchedCoordinates ThetaHardyPowerTail ThetaHardyPowerPeriods
open ThetaHardyOrbitProduct ThetaHardyPrimeDamping ThetaHardyInteractionProduct ThetaSignedExtremeSpectrum

def mask (S : Finset ℕ) (z : ℕ×ℕ) := S.filter (fun p => p∣z.2)
def delta (d : ℝ) (z : ℕ×ℕ) (x : G) (c : Choice) := term d z (translation c*x)-term d z x
def error (d : ℝ) (z : ℕ×ℕ) (x : G) (s : List Choice) :=
  term d z (joint s*x)-term d z x-(s.map (delta d z x)).sum

lemma cons_joint (c : Choice) (s : List Choice) (x : G) :
    joint (c::s)*x=joint s*(translation c*x) := by simp [joint,mul_left_comm,mul_assoc]

lemma support_joint (D : Finset ℕ) (s : List Choice) (z : ℕ×ℕ)
    (ok : ∀ c∈s,c.prime∉D → ¬c.prime∣z.2) (d : ℝ) (x : G) :
    term d z (joint s*x)=term d z (joint (retained D s)*x) := by
  induction s generalizing x with
  | nil => rfl
  | cons c s ih =>
    have rest := fun e he => ok e (List.mem_cons_of_mem c he)
    by_cases h : c.prime∈D
    · simp only [retained,List.filter_cons,decide_eq_true h,if_true]
      rw [cons_joint,cons_joint]
      exact ih rest _
    · have eq : retained D (c::s)=retained D s := by simp [retained,h]
      rw [eq,show joint (c::s)*x=translation c*(joint s*x) by simp [joint,mul_assoc]]
      rw [show term d z (translation c*(joint s*x))=term d z (joint s*x) from
        fixed_term c.hp c.unit (ok c (by simp) h) d (joint s*x)]
      exact ih rest _

lemma support_error (D : Finset ℕ) (s : List Choice) (z : ℕ×ℕ)
    (ok : ∀ c∈s,c.prime∉D → ¬c.prime∣z.2) (d : ℝ) (x : G) :
    error d z x s=error d z x (retained D s) := by
  unfold error
  rw [support_joint D s z ok d x]
  congr 1
  induction s with
  | nil => rfl
  | cons c s ih =>
    have rest := ih (fun e he => ok e (List.mem_cons_of_mem c he))
    by_cases h : c.prime∈D
    · simpa [retained,h] using congrArg (fun a => delta d z x c+a) rest
    · have eq : delta d z x c=0 := sub_eq_zero.mpr (fixed_term c.hp c.unit (ok c (by simp) h) d x)
      simpa [retained,h,eq] using rest

lemma zero_short (s : List Choice) (hs : s.length≤1) (d : ℝ) (z : ℕ×ℕ) (x : G) :
    error d z x s=0 := by
  cases s with
  | nil => simp [error,joint]
  | cons c s =>
    have : s=[] := List.length_eq_zero_iff.mp (by simpa using hs)
    subst s
    simp [error,joint,delta]

theorem error_bound (s : List Choice) (d : ℝ) (z : ℕ×ℕ) (x : G) :
    |error d z x s|≤2*((s.length:ℝ)+1)*weight z^(1+d) := by
  let w := weight z^(1+d)
  have base (y : G) : ‖term d z y-term d z x‖≤2*w :=
    (norm_sub_le ..).trans ((add_le_add (majorant d z y) (majorant d z x)).trans_eq (by dsimp [w];ring))
  have acc (l : List Choice) : ‖(l.map (delta d z x)).sum‖≤(l.length:ℝ)*(2*w) := by
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      exact (norm_add_le ..).trans ((add_le_add (base (translation c*x)) ih).trans_eq (by ring))
  change ‖(term d z (joint s*x)-term d z x)-(s.map (delta d z x)).sum‖≤_
  exact (norm_sub_le ..).trans ((add_le_add (base _) (acc s)).trans_eq (by dsimp [w];ring))

#print axioms support_error
#print axioms error_bound
end Arxiv.«2501.03234».ThetaHardyRowInteractions
