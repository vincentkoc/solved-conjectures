import Erdos478ForecastAtomTails
import Erdos478SparseBandCoefficients

/-! # The exact probability at each count of rare factorial-gap answers -/

namespace Erdos478.ForecastAtoms
open Finset
open scoped Classical
noncomputable section

def baseline (s : Finset ℕ) : ℝ := ∏ l∈s,(1-rate l)
def odds (l : ℕ) : ℝ := rate l/(1-rate l)
def level (s : Finset ℕ) (h : ℕ) : ℝ :=
  ∑ t∈s.powerset, if t.card=h then atom s t else 0

theorem factor (s t : Finset ℕ) (sub : t⊆s) (ok : ∀ l∈s, 1<l) :
    atom s t = baseline s * ∏ l∈t,odds l := by
  have f (l) (hl : l∈s) : (if l∈t then rate l else 1-rate l)=
      (1-rate l)*(if l∈t then odds l else 1) := by
    have p : 0<1-rate l := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast ok l hl))
    by_cases ht : l∈t
    · simp only [ht,if_true,odds]
      field_simp
    · simp [ht]
  rw [atom,prod_congr rfl f,prod_mul_distrib,← prod_filter]
  have eq : s.filter (·∈t)=t := by ext; simp only [mem_filter];exact and_iff_right_of_imp (fun h => sub h)
  rw [eq,baseline]

theorem level_eq (s : Finset ℕ) (h : ℕ) (ok : ∀ l∈s, 1<l) :
    level s h=baseline s*SparseBand.coeff odds s h := by
  rw [level,SparseBand.coeff,mul_sum]
  apply sum_congr rfl
  intro t ht
  split_ifs
  · exact factor s t (mem_powerset.mp ht) ok
  · rw [mul_zero]

theorem below_succ (s : Finset ℕ) (h : ℕ) : below s (h+1)=below s h+level s h := by
  simp only [below,level,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  by_cases lt : t.card < h
  · simp [lt,lt.ne,lt.trans_le h.le_succ]
  · by_cases eq : t.card=h
    · simp [eq]
    · have hi : ¬t.card < h+1 := by omega
      simp [lt,eq,hi]

theorem below_sum (s : Finset ℕ) (m : ℕ) : below s m=∑ h∈range m,level s h := by
  induction m with
  | zero => simp [below]
  | succ m ih => rw [below_succ,ih,sum_range_succ]

theorem total_mass (s : Finset ℕ) : (∑ t∈s.powerset,atom s t)=1 := by
  induction s using Finset.induction_on with
  | empty => simp [atom]
  | insert l s fresh ih =>
    rw [sum_powerset_insert fresh]
    have a := sum_congr (s₁:=s.powerset) rfl (fun t ht => unmarked fresh (mem_powerset.mp ht))
    have b := sum_congr (s₁:=s.powerset) rfl (fun t _ => marked t fresh)
    rw [a,b,← mul_sum,← mul_sum,ih]
    ring

#print axioms level_eq
#print axioms below_sum
#print axioms total_mass
end
end Erdos478.ForecastAtoms
