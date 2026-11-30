import Green53LogRadiusEstimates
import Green53ForcedZeroSections

/-! # Uniform bounds for every admissible radius -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking
  Green53MedianQuotientThreshold Green53ThreeZeroHammingWindow
namespace Green53GrowingRadiusCodimension
open scoped Classical

def admissible_budget (K n s : ℕ) : Prop :=
  3≤ s ∧ s≤n ∧ 2*(K*(2+2^(codimension_budget K s-1)))≤n

def all_alphabets {K n : ℕ} (b : Fin K→Frame n) : Prop :=
  ∀ s,admissible_budget K n s → dense_alphabet b (codimension_budget K s-1) s

theorem all_alphabets_rate {K : ℕ} (hk : 0<K) (n : ℕ) :
    fail_share K n all_alphabets≤((n:ℝ)+1)*(1/2:ℝ)^(n/2) := by
  classical
  let U := (range (n+1)).filter (admissible_budget K n)
  let Q (s : ℕ) (b : Fin K→Frame n) := ¬dense_alphabet b (codimension_budget K s-1) s
  rw [failure_mass]
  have bnd := mass_cover U (fun b : Fin K→Frame n => ¬all_alphabets b) Q (by
    intro b hb
    unfold all_alphabets at hb
    push_neg at hb
    obtain ⟨s,ok,no⟩ := hb
    exact ⟨s,mem_filter.mpr ⟨mem_range.mpr (by have := ok.2.1; omega),ok⟩,no⟩)
  have one (s) (hs : s∈U) : mass (Q s)≤(1/2:ℝ)^(n/2) := by
    obtain ⟨enough,_,entropy⟩ := (mem_filter.mp hs).2
    have pos := budget_pos hk enough
    exact (failure_mass ..).symm.le.trans (finite_exceptions enough (by omega) entropy)
  apply (bnd.trans (sum_le_sum one)).trans
  simp only [sum_const,nsmul_eq_mul]
  have count : U.card≤n+1 := (card_filter_le ..).trans_eq (card_range _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

theorem codimension_window {K n s R : ℕ} (hk : 0<K) {b : Fin K→Frame n}
    (cap : exact_caps b) (good : all_alphabets b) (ok : admissible_budget K n s)
    (rad : n+s=2*(R+1)) (allow : R≤n/2+n/cap_scale K)
    (c : Fin K→Cube n) (T : Finset (Cube n)) (few : 2*T.card<2^(n/4)) :
    codimension_budget K s≤n-radius_dimension b c R T ∧ n-radius_dimension b c R T≤K*s := by
  let d := codimension_budget K s-1
  have pos := budget_pos hk ok.1
  have next : d+1=codimension_budget K s := by dsimp [d]; omega
  have entropy : 2*(K*(2+2^d))≤n := ok.2.2
  have base := Nat.le_mul_of_pos_left (2+2^d) hk
  have power := Nat.lt_two_pow_self (n:=d)
  have len : d+1≤n := by omega
  have good' : dense_alphabet b d (s-1+1) := by
    have hi := ok.1
    rw [Nat.sub_add_cancel (by omega : 1≤ s)]
    exact good s ok
  have upper := dimension_ceiling (R:=R) good' (by have := ok.1; omega) (by have := ok.1; omega) (by omega : d≤n) c T
  have lower := forced_dimension cap ok.2.1 rad.ge allow c T few
  omega

end Green53GrowingRadiusCodimension

#print axioms Green53GrowingRadiusCodimension.admissible_budget
#print axioms Green53GrowingRadiusCodimension.all_alphabets
#print axioms Green53GrowingRadiusCodimension.all_alphabets_rate
#print axioms Green53GrowingRadiusCodimension.codimension_window
