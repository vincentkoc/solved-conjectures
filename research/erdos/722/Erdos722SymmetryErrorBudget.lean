import Erdos722SecondTranslationGap
import Erdos722FirstCorrectionLimit

/-! # Error from multiple symmetries and from smaller zero sets -/
namespace Erdos722.PathTransport
open Finset QuadCompletion QuadSwitch FourPoint BinaryFlats
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

def offPlaneMass (q : ℕ) (M : Matching (Cube (q+1))) :=
  ∑ t : Cube (q+1) → Fibre, if t≠0 ∧ (zeroSites t).card≠2^q then fixedCount M t else 0

theorem off_plane_bound {q : ℕ} (hq : 2≤q) (M : Matching (Cube (q+1))) :
    2^(blockNumber (2^(q+1))/32)*offPlaneMass q M≤4^(2^(q+1))*planeMass q := by
  let G := Cube (q+1) → Fibre
  have card : Fintype.card G=4^(2^(q+1)) := by simp [G,Cube,Fibre]
  rw [offPlaneMass,mul_sum]
  calc
    _≤∑ _t : G, planeMass q := by
      apply sum_le_sum
      intro t _
      split
      · rename_i h
        by_cases positive : 0<fixedCount M t
        · have closed := zero_closed_of_fixed positive
          have small := (zero_dichotomy h.1 closed).resolve_left h.2
          rw [fixed_count_zero_set,flat_mass closed]
          exact small_mass_gap hq closed small
        · simp [Nat.eq_zero_of_not_pos positive]
      · simp
    _=_ := by simp [card]

private theorem growth {q : ℕ} (hq : 5≤q) :
    let n := 2^(q+1)
    q+4*n+2≤blockNumber n/32 := by
  by_cases edge : q=5
  · subst q;decide +kernel
  let n := 2^(q+1)
  have large : 128≤n := (Nat.pow_le_pow_right (by decide : 0<2) (show 7≤q+1 by omega) : 2^7≤_)
  have big : 4608≤(n-1)*(n-2) := (show 4608≤127*126 by decide).trans (Nat.mul_le_mul (by omega) (by omega))
  have qb : q≤n := (Nat.lt_two_pow_self (n:=q+1)).le.trans' (by omega)
  have f : 24*blockNumber n=n*(n-1)*(n-2) := triple_block_number (q+1)
  have h := Nat.mul_le_mul_left n big
  have b : 192*n≤blockNumber n := by nlinarith only [h,f]
  change q+4*n+2≤blockNumber n/32
  omega

theorem plane_term_positive (q : ℕ) : 0<hyperplaneTerm q := by
  have n : 2≤2^(q+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤q+1)
  have pos : 0<2^(q+1)-1 := by omega
  unfold hyperplaneTerm
  rw [plane_mass_formula]
  positivity

/-- The error in counting by a unique hyperplane symmetry is exponentially
small even after summing over all ordered pairs of translations. -/
theorem symmetry_error_small {q : ℕ} (hq : 5≤q) (M : Matching (Cube (q+1))) :
    2^q*(pairMass M+offPlaneMass q M+lowerTerms q)≤hyperplaneTerm q := by
  let n := 2^(q+1)
  let K := 2^(blockNumber n/32)
  let H := planeMass q
  let E := pairMass M+offPlaneMass q M+lowerTerms q
  have hp := joint_mass_total (q:=q) (by omega) M
  have ho := off_plane_bound (q:=q) (by omega) M
  have hl := lower_terms_bound (q:=q) (by omega)
  change K*pairMass M≤16^n*H at hp
  change K*offPlaneMass q M≤4^n*H at ho
  change K*lowerTerms q≤4^n*H at hl
  have order := Nat.mul_le_mul_right H (Nat.pow_le_pow_left (by decide : 4≤16) n)
  have upper : K*E≤4*(16^n*H) := by dsimp [E];rw [mul_add,mul_add];omega
  have exp := growth hq
  have power : 4*16^n*2^q≤K := by
    calc
      4*16^n*2^q=2^(q+4*n+2) := by rw [pow_add,pow_add,pow_mul];ring
      _≤K := Nat.pow_le_pow_right (by decide) exp
  have scaled := (Nat.mul_le_mul_right E power).trans upper
  have cancel : (4*16^n)*(2^q*E)≤(4*16^n)*H := by simpa only [mul_assoc] using scaled
  have small := Nat.le_of_mul_le_mul_left cancel (by positivity)
  have n2 : 2≤n := (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤q+1 by omega) : 2^1≤_)
  have coef : 0<2*(n-1)*3^(2^q) := by
    have pos : 0<n-1 := by omega
    positivity
  exact small.trans (Nat.le_mul_of_pos_left H coef)

#print axioms offPlaneMass
#print axioms off_plane_bound
#print axioms plane_term_positive
#print axioms symmetry_error_small
end
end Erdos722.PathTransport
