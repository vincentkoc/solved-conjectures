import HosoyaPrimitiveQuadraticParity
import HosoyaProgressionRankIndices
import HosoyaInertGapCarrierCriterion

/-! An unrestricted divisor whose target order is divisible by four lies
in one quarter of the reduced residue classes modulo 440. -/
namespace Arxiv.«2211.10788».FormIndexSupport
open Finset JointCoindexLaw AlmostPrimeSupport SimultaneousPrimitive NormOrderGaps
open HosoyaCoindexFibres ProgressionDensities DicksonDivisors
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def elevenResidue (n : ℕ) : Prop := n%11 ∈ ({1,3,4,5,9} : Finset ℕ)
instance (n : ℕ) : Decidable (elevenResidue n) := inferInstanceAs (Decidable (_ ∈ (_ : Finset ℕ)))

def dyadicClass (n : ℕ) : Prop :=
  if n%5=2 ∨ n%5=3 then n%8=7 ∨ (n%8=3 ∧ elevenResidue n)
  else n%8=1 ∧ elevenResidue n

instance (n : ℕ) : Decidable (dyadicClass n) := by unfold dyadicClass;infer_instance

theorem four_cover {p : ℕ} [pr : Fact p.Prime] (big : 11 < p)
    (hit : ∃ n,p∣lucasFibonacciSum n) (four : 4∣targetOrder p) : dyadicClass p := by
  have dvd := (upper_occurs_iff_order_dvd (by omega) (by omega)).mp hit
  have fourZ := four.trans dvd
  have fourM := four.trans (order_divisors big).1
  have sq11 : IsSquare (p:ZMod 11) ↔ elevenResidue p := by
    have tag : ∀ x : ZMod 11,IsSquare x ↔ x.val=0 ∨ x.val∈({1,3,4,5,9} : Finset ℕ) := by decide
    have ne : p%11≠0 := fun h => (by
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) pr.out).mp (Nat.dvd_of_mod_eq_zero h)
      omega : False)
    simp only [tag,ZMod.val_natCast,ne,false_or,elevenResidue]
  have eightJ (sq : IsSquare (11:ZMod p)) : 8∣groupSize p := by
    have jt : targetIndex p*targetOrder p=groupSize p := Nat.div_mul_cancel (order_divisors big).1
    rw [←jt]
    exact Nat.mul_dvd_mul ((target_even big).mpr sq) four
  rw [torus_size big] at fourM
  unfold dyadicClass
  split_ifs with inert
  · rw [if_pos inert] at fourM
    have mod4 : p%4=3 := by omega
    have conv := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p:=p) (q:=11) mod4 (by decide) (by omega)
    by_cases e : elevenResidue p
    · have class8 : p%8=7 ∨ p%8=3 := by
        have reduce : p%8%4=p%4 := Nat.mod_mod_of_dvd p (by decide)
        have bound := Nat.mod_lt p (by decide : 0 < 8)
        omega
      exact class8.imp_right (fun h => ⟨h,e⟩)
    · obtain hv := eightJ (conv.mpr (sq11.not.mpr e))
      rw [torus_size big,if_pos inert] at hv
      omega
  · rw [if_neg inert] at fourM
    have mod4 : p%4=1 := by omega
    have src := (source_even big).mpr (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p%4≠3))
    have ei : coindex p∣targetIndex p := by
      change groupSize p/fibonacciStepRank p 1∣groupSize p/targetOrder p
      exact Nat.div_dvd_div_left (order_divisors big).2 dvd
    have zero := (target_even big).mp (src.trans ei)
    have hv := eightJ zero
    rw [torus_size big,if_neg inert] at hv
    have conv := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=p) (q:=11) mod4 (by decide)
    exact ⟨by omega,sq11.mp (conv.mp zero)⟩

def dyadicBank := ((range 440).filter (fun n => n.Coprime 440 ∧ dyadicClass n))

theorem dyadic_bank_size : dyadicBank.card=40 := by decide +kernel

theorem bank_covers {p : ℕ} (pr : p.Prime) (big : 11 < p) (h : dyadicClass p) :
    p%440∈dyadicBank := by
  have cop : p.Coprime 440 := pr.coprime_iff_not_dvd.mpr (by
    intro h
    rw [show (440:ℕ)=2^3*5*11 by decide] at h
    rcases pr.dvd_mul.mp h with part|eleven
    · rcases pr.dvd_mul.mp part with two|five
      · exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)) (pr.dvd_of_dvd_pow two)
      · exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega : 5 < p)) five
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) big) eleven)
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),(Nat.mod_modEq p 440).gcd_eq.trans cop.gcd_eq_one,?_⟩
  simpa only [dyadicClass,elevenResidue,Nat.mod_mod_of_dvd _ (by decide : 5∣440),
    Nat.mod_mod_of_dvd _ (by decide : 8∣440),Nat.mod_mod_of_dvd _ (by decide : 11∣440)] using h

#print axioms four_cover
#print axioms dyadic_bank_size
#print axioms bank_covers
end Arxiv.«2211.10788».FormIndexSupport
