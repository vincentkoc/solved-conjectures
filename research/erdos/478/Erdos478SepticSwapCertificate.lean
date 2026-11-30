import Erdos478ModularGapIndependence
import Erdos478LowGapBezout
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Tactic

/-! A regular prime certifies an entire symmetric septic factor while
fixing both roots of the quadratic gap. -/
namespace Erdos478.PoissonGaps.Septic
open Polynomial Equiv Finset Filter LocalWitness FirstCollision BinaryGap FrobeniusCounts
  LowGapAction GapDensity SplittingDensity GapSieve
open scoped Classical Topology
noncomputable section
local instance prime3659 : Fact (Nat.Prime 3659) := ⟨by norm_num1⟩

theorem modulus : (3659:ZMod 3659)=0 := by decide +kernel

theorem two_factors (x : ZMod 3659) : x*(x-1)-1=(x-61)*(x-3599) := by
  linear_combination (x-60)*modulus

theorem seven_factors (x : ZMod 3659) :
    x*(x-1)*(x-2)*(x-3)*(x-4)*(x-5)*(x-6)-1 =
      (x-171)*(x-1199)*(x-1673)*(x-3287)*(x-3572)*(x^2+2563*x+1801) := by
  linear_combination (2*x^6-2660*x^5-10049437*x^4+28590821905*x^3-
    21057464282977*x^2+2805446969197435*x+1982319677814193)*modulus

theorem quadratic_nonzero (x : ZMod 3659) : x^2+2563*x+1801≠0 := by
  intro h
  have cert : ¬IsSquare (1178 : ZMod 3659) := by
    rw [ZMod.euler_criterion (p:=3659) (by decide)]
    decide +kernel
  apply cert
  refine ⟨2*x+2563,?_⟩
  linear_combination -4*h-1793*modulus

def falling (x : ZMod 3659) : ℕ → ZMod 3659
  | 0 => 1
  | n+1 => falling x n*(x-n)

theorem eval_gap (x : ZMod 3659) (k : ℕ) :
    (gapPoly k).eval₂ (Int.castRingHom _) x=falling x k-1 := by
  have step (m : ℕ) : (descPochhammer (ZMod 3659) m).eval x=falling x m := by
    induction m with
    | zero => simp [falling]
    | succ m ih => simp [descPochhammer_succ_right,ih,falling]
  rw [gapPoly,←eval_map,Polynomial.map_sub,descPochhammer_map,Polynomial.map_one,eval_sub,eval_one,step]

theorem count_of_roots (k : ℕ) (T : Finset (ZMod 3659))
    (h : ∀ x,(gapPoly k).eval₂ (Int.castRingHom _) x=0 ↔ x∈T) : primeRoots (gapPoly k) 3659=T.card := by
  exact (Nat.card_congr (Equiv.subtypeEquivRight h : RootPairs.solutions (gapPoly k) (ZMod 3659) ≃ T)).trans (Nat.card_eq_finsetCard T)

theorem quadratic_count : primeRoots (gapPoly 2) 3659=2 := by
  let T : Finset (ZMod 3659) := {61,3599}
  rw [count_of_roots 2 T]
  · decide +kernel
  · intro x
    rw [eval_gap,show falling x 2=x*(x-1) by norm_num [falling],two_factors]
    simp [T,mul_eq_zero,sub_eq_zero]

theorem septic_count : primeRoots (gapPoly 7) 3659=5 := by
  let T : Finset (ZMod 3659) := {171,1199,1673,3287,3572}
  rw [count_of_roots 7 T]
  · decide +kernel
  · intro x
    rw [eval_gap,show falling x 7=x*(x-1)*(x-2)*(x-3)*(x-4)*(x-5)*(x-6) by norm_num [falling],seven_factors]
    simp [T,mul_eq_zero,sub_eq_zero,quadratic_nonzero,or_assoc]

theorem septic_quadratic_law (pit : DegreeOnePrimeIdealTheorem) (E : ℕ → Prop) (F : ℕ → Bool) :
    Tendsto (fun X => fraction X (fun p => E (endpoints 2 p).card ∧ F (endpoints 7 p).card))
      atTop (𝓝 (density {2} (fun a => E (a ⟨2,by simp⟩)) *
        uniform (Perm (Fin 7)) (fun z => if F (pointCount z) then 1 else 0))) := by
  refine RelativeGap.modular_independent_density pit {2} (l:=7) (by decide) (by simp) 3659 ?_ ?_
    (by rw [septic_count]) (fun u => E (u ⟨2,by simp⟩)) F
  · intro k hk
    rcases mem_insert.mp hk with rfl|h
    · exact low_gap_regular (by decide) (by decide) (by decide +kernel)
    · have e : k=2 := mem_singleton.mp h
      subst k
      exact low_gap_regular (by decide) (by decide) (by decide +kernel)
  · intro k hk
    simpa only [mem_singleton.mp hk] using quadratic_count
theorem symmetric_zero (n : ℕ) :
    uniform (Perm (Fin n)) (fun g => if pointCount g=0 then (1:ℝ) else 0)=
      (numDerangements n:ℝ)/n.factorial := by
  have eq : (univ.filter fun g : Perm (Fin n) => pointCount g=0)=(derangements (Fin n)).toFinset := by
    ext g
    rw [Set.mem_toFinset]
    simp [pointCount,derangements,Finset.filter_eq_empty_iff]
  simp only [uniform,LinearMap.coe_mk,AddHom.coe_mk,sum_boole,eq,Fintype.card_perm,Fintype.card_fin]
  rw [Set.toFinset_card,card_derangements_fin_eq_numDerangements]

theorem septic_zero : uniform (Perm (Fin 7)) (fun g => if pointCount g=0 then (1:ℝ) else 0)=103/280 := by
  rw [symmetric_zero]
  norm_num [numDerangements,Nat.factorial]
#print axioms septic_zero
#print axioms seven_factors
#print axioms septic_count
#print axioms septic_quadratic_law
end
end Erdos478.PoissonGaps.Septic
