import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-! A degree-bounded Euclidean certificate for a polynomial resultant. -/

namespace Erdos478.DiscriminantCharacters
open Polynomial
variable {K : Type*} [CommRing K]

/-- A remainder equation reduces the Sylvester determinant, even when the
degrees supplied by a larger coefficient ring are only upper bounds. -/
theorem remainder_step {f g u r : K[X]} {m n e : ℕ} (hdiv : f = r+g*u)
    (hu : u.natDegree+n ≤ m) (hg : g.natDegree ≤ n) (hr : r.natDegree ≤ e) (he : e ≤ m) :
    f.resultant g m n = (-1)^(m*n)*g.coeff n^(m-e)*g.resultant r n e := by
  calc
    f.resultant g m n = (-1)^(m*n)*g.resultant f n m := resultant_comm _ _ _ _
    _ = (-1)^(m*n)*g.resultant r n m := by
      rw [hdiv,resultant_add_mul_right _ _ _ _ _ hu hg]
    _ = _ := by
      have grow := resultant_add_right_deg g r n e (m-e) hr
      rw [Nat.add_sub_of_le he] at grow
      rw [grow,mul_assoc]

/-- Modulo a prime, a drop in the derivative's degree has no effect on the
initial resultant when the gap polynomial is monic. -/
theorem remove_padding {f g : K[X]} {m n : ℕ} (hm : f.Monic) (hd : f.natDegree = m)
    (hg : g.natDegree ≤ n) : f.resultant g m n = f.resultant g m g.natDegree := by
  have h := resultant_add_right_deg f g m g.natDegree (n-g.natDegree) le_rfl
  rw [Nat.add_sub_of_le hg,←hd,coeff_natDegree,hm.leadingCoeff,one_pow,one_mul] at h
  simpa only [hd] using h

#print axioms remainder_step
#print axioms remove_padding
end Erdos478.DiscriminantCharacters
