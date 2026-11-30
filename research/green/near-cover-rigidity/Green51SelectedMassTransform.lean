import Green51EmptyBinTiltLaw
import Mathlib.Data.Nat.Choose.Bounds

/-! # A finite binomial transform controlled by the tilted law -/

open scoped Pointwise

open Finset Real Green51EmptyBinFrontier Green51NearTilingMenus
namespace Green51NearCoverRigidity
open scoped Classical

noncomputable def mask (S : Finset ℕ) (s : ℝ) (j : ℕ) := if j∈S then exp (-s) else 1

noncomputable def doubly_tilted (t : ℝ) (S : Finset ℕ) (s : ℝ) (j : ℕ) :=
  hole_weight (penalty t) j*mask S s j

theorem mask_positive (S : Finset ℕ) (s : ℝ) (j : ℕ) : 0< mask S s j := by
  unfold mask;split <;> positivity

theorem masked_sum {t : ℝ} (tp : 0<t) (S R : Finset ℕ) (s : ℝ) :
    (∑ j∈R,atom t j*mask S s j)≤1+(exp (-s)-1)*event_mass t S := by
  let T := R∪S
  have ext : (∑ j∈R,atom t j*mask S s j)≤∑ j∈T,atom t j*mask S s j :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun i _ _ => (mul_pos (atom_pos tp _) (mask_positive _ _ _)).le)
  apply ext.trans
  have eq (j : ℕ) : atom t j*mask S s j=atom t j+(if j∈S then (exp (-s)-1)*atom t j else 0) := by
    by_cases h : j∈S <;> simp [mask,h] <;> ring
  simp only [eq,sum_add_distrib,sum_ite_mem,T,Finset.inter_eq_right.mpr (show S⊆R∪S from subset_union_right),
    ←mul_sum,event_mass]
  exact add_le_add (event_bounds tp T).2 le_rfl

theorem poly_upper {t : ℝ} (tp : 0<t) {a : ℕ} (ap : 0<a) (S : Finset ℕ) (s : ℝ) :
    polynomial (t/a) a (doubly_tilted t S s)≤t*exp t*(1+(exp (-s)-1)*event_mass t S) := by
  have ar : (0:ℝ)<a := by exact_mod_cast ap
  have hpos (j : ℕ) : 0≤hole_weight (penalty t) j := by
    have pp : 0<penalty t := by rw [penalty_eq tp];positivity [share_pos tp]
    unfold hole_weight;split <;> positivity
  unfold polynomial
  apply le_trans _ (mul_le_mul_of_nonneg_left (masked_sum tp S (range (a+1)) s) (mul_pos tp (exp_pos t)).le)
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have bnd := mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div (α:=ℝ) j a)
    (show 0≤(t/a)^j*doubly_tilted t S s j from mul_nonneg (pow_nonneg (div_nonneg tp.le ar.le) _)
      (mul_nonneg (hpos j) (mask_positive _ _ _).le))
  apply bnd.trans_eq
  unfold atom doubly_tilted
  rw [div_pow]
  field_simp

end Green51NearCoverRigidity

#print axioms Green51NearCoverRigidity.mask
#print axioms Green51NearCoverRigidity.doubly_tilted
#print axioms Green51NearCoverRigidity.mask_positive
#print axioms Green51NearCoverRigidity.masked_sum
#print axioms Green51NearCoverRigidity.poly_upper
