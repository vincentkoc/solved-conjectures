import ThetaHardyAdditivePeriods
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! At every finite prime prefix the best additive fit is attained, even when the sample has no primes. -/
noncomputable section
open Finset Metric
namespace Arxiv.«2501.03234».ThetaRefittedTrainingSpace
open ThetaNaturalPrimeMeans (primeMean)
open ThetaHardyAdditivePeriods (bank periodic)

abbrev Training (X : ℕ) := EuclideanSpace ℝ (↥(Nat.primesLE X))
def sample (X : ℕ) (f : ℕ → ℝ) : Training X := WithLp.toLp 2 (fun p => f p.val)
def space (h X : ℕ) : Submodule ℝ (Training X) where
  carrier := {x | ∃ g,periodic h g ∧ ∀ p : ↥(Nat.primesLE X),x p=bank h g p.val}
  zero_mem' := ⟨fun _ _ => 0,fun _ _ _ => rfl,fun _ => by simp [bank]⟩
  add_mem' := by
    rintro _ _ ⟨g,pg,eg⟩ ⟨k,pk,ek⟩
    refine ⟨fun d p => g d p+k d p,fun d m p => by simp only [pg d m p,pk d m p],?_⟩
    intro p
    simp only [PiLp.add_apply,eg,ek,bank,sum_add_distrib]
  smul_mem' := by
    rintro c _ ⟨g,pg,eg⟩
    refine ⟨fun d p => c*g d p,fun d m p => by simp only [pg d m p],?_⟩
    intro p
    simp only [PiLp.smul_apply,smul_eq_mul,eg,bank,←mul_sum]

lemma distance (X : ℕ) (f g : ℕ → ℝ) :
    (dist (sample X f) (sample X g))^2=∑ p∈Nat.primesLE X,(f p-g p)^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simpa only [sample,PiLp.toLp_apply,Real.dist_eq,sq_abs] using
    (sum_coe_sort (Nat.primesLE X) (fun p => (f p-g p)^2))

theorem minimum (h X : ℕ) (f : ℕ → ℝ) : ∃ g,periodic h g ∧ ∀ k,periodic h k →
    primeMean (fun p => (f p-bank h g p)^2) X≤primeMean (fun p => (f p-bank h k p)^2) X := by
  let V := space h X
  obtain ⟨y,hy,eq⟩ := V.closed_of_finiteDimensional.exists_infDist_eq_dist
    (show (V:Set (Training X)).Nonempty from ⟨0,V.zero_mem⟩) (sample X f)
  obtain ⟨g,hg,ey⟩ := hy
  have yy : y=sample X (bank h g) := by ext p;exact ey p
  rw [yy] at eq
  refine ⟨g,hg,?_⟩
  intro k hk
  have mem : sample X (bank h k)∈V := ⟨k,hk,fun _ => rfl⟩
  have bound := eq.symm.trans_le (infDist_le_dist_of_mem (x:=sample X f) mem)
  have squares := pow_le_pow_left₀ (dist_nonneg) bound 2
  rw [distance,distance] at squares
  exact div_le_div_of_nonneg_right squares (Nat.cast_nonneg _)

end Arxiv.«2501.03234».ThetaRefittedTrainingSpace
#print axioms Arxiv.«2501.03234».ThetaRefittedTrainingSpace.minimum
