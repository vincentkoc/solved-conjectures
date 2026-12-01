import Green93RemainderDiscriminant

/-! Absolute discriminant of a monic product, including non-unit resultants. -/

open Polynomial
open Green93RemainderDiscriminant

namespace Green93ResultantProduct

noncomputable def rootValue (f g : ℂ[X]) : ℂ := (f.roots.map g.eval).prod

theorem resultant_value {f : ℂ[X]} (hf : f.Monic) (g : ℂ[X]) {t : ℕ}
    (ht : g.natDegree ≤ t) : f.resultant g f.natDegree t = rootValue f g := by
  rw [resultant_eq_prod_eval _ _ _ ht (IsAlgClosed.splits _), hf.leadingCoeff, one_pow, one_mul]
  rfl

theorem derivative_value {f : ℂ[X]} (hf : f.Monic) (hd : 0 < f.natDegree) :
    ‖f.discr‖ = ‖rootValue f f.derivative‖ := by
  have h := resultant_deriv (natDegree_pos_iff_degree_pos.mp hd)
  rw [resultant_value hf _ (natDegree_derivative_le _), hf.leadingCoeff] at h
  simpa [norm_mul, norm_pow] using congrArg norm h.symm

theorem product_value {f g : ℂ[X]} (hf : f.Monic) (hg : g.Monic) :
    rootValue (f*g) (f*g).derivative =
    rootValue f f.derivative * rootValue f g * (rootValue g f * rootValue g g.derivative) := by
  have left : f.roots.map (f*g).derivative.eval =
      f.roots.map (fun z => f.derivative.eval z * g.eval z) := by
    apply Multiset.map_congr rfl
    intro z hz
    have h := (mem_roots hf.ne_zero).mp hz
    simp [derivative_mul, Polynomial.IsRoot.def.mp h]
  have right : g.roots.map (f*g).derivative.eval =
      g.roots.map (fun z => f.eval z * g.derivative.eval z) := by
    apply Multiset.map_congr rfl
    intro z hz
    have h := (mem_roots hg.ne_zero).mp hz
    simp [derivative_mul, Polynomial.IsRoot.def.mp h]
  simp only [rootValue, roots_mul (mul_ne_zero hf.ne_zero hg.ne_zero), Multiset.map_add,
    Multiset.prod_add, left, right, Multiset.prod_map_mul]

theorem complex_product {f g : ℂ[X]} (hf : f.Monic) (hg : g.Monic)
    (hd : 0 < f.natDegree) (he : 0 < g.natDegree) :
    ‖(f*g).discr‖ = ‖f.discr‖ * ‖g.discr‖ * ‖f.resultant g‖^2 := by
  have hdg : 0 < (f*g).natDegree := by rw [natDegree_mul hf.ne_zero hg.ne_zero]; omega
  have hc := congrArg norm (resultant_comm f g f.natDegree g.natDegree)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hc
  rw [resultant_value hf _ le_rfl, resultant_value hg _ le_rfl] at hc
  rw [derivative_value (hf.mul hg) hdg, product_value hf hg, derivative_value hf hd,
    derivative_value hg he, resultant_value hf _ le_rfl]
  simp only [norm_mul, ← hc]
  ring

theorem abs_discr_mul {f g : ℤ[X]} (hf : f.Monic) (hg : g.Monic)
    (hd : 0 < f.natDegree) (he : 0 < g.natDegree) :
    |(f*g).discr| = |f.discr| * |g.discr| * |f.resultant g|^2 := by
  let φ := Int.castRingHom ℂ
  have hdg : 0 < (f*g).natDegree := by rw [natDegree_mul hf.ne_zero hg.ne_zero]; omega
  have h := complex_product (hf.map φ) (hg.map φ) (by rwa [hf.natDegree_map])
    (by rwa [hg.natDegree_map])
  rw [← Polynomial.map_mul, discr_cast (hf.mul hg) hdg, discr_cast hf hd, discr_cast hg he,
    hf.natDegree_map, hg.natDegree_map, resultant_map_map] at h
  change ‖((f*g).discr : ℂ)‖ = ‖(f.discr : ℂ)‖ * ‖(g.discr : ℂ)‖ * ‖(f.resultant g : ℂ)‖^2 at h
  simp only [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] at h
  exact_mod_cast h

end Green93ResultantProduct
