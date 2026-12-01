import CunninghamJonesEvenTraceGalois
import CunninghamJonesEvenTraceFamily
import CunninghamJonesGeometricGroup

/-! Generic nonvanishing uses the geometric symmetric group of the Jones polynomial. -/
namespace CunninghamChain.JonesEvenTrace
open Polynomial Finset MulAction IntermediateField JonesMonodromy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I]

theorem generic_shift {n : ℕ} :
    let p:=geom ℂ n
    shifted n (1-AdjoinSimple.gen ℂ (parameter p))=genericFibre p := by
  dsimp only
  unfold shifted genericFibre geom
  rw [sum_range_succ',Polynomial.map_add,Polynomial.map_sum]
  simp only [Polynomial.map_pow,Polynomial.map_X,pow_zero,Polynomial.map_one,map_sub,map_one]
  ring

theorem parameter_nonzero (A : ℤ[X]) (s : Finset I) {n : ℕ} (hn : 1<n)
    (degree : Fintype.card I=n) (nonempty : s.Nonempty) (proper : ∃ b, b∉s)
    (pos : 0<A.natDegree) (small : A.natDegree<n) : parameterPolynomial n A s≠0 := by
  let p:=geom ℂ n
  let f:=genericFibre p
  have pp : 0<p.natDegree := by rw [(geom_shape n).2];omega
  have shape:=genericFibre_shape (geom_shape (K:=ℂ) n).1 pp
  have d : f.natDegree=n:=shape.2.trans (geom_shape n).2
  have mf:=genericFibre_minpoly (geom_shape (K:=ℂ) n).1 pp
  have hi : IsIntegral (baseField p) (RatFunc.X : RatFunc ℂ) := by
    by_contra h
    exact shape.1.ne_zero (mf.trans (minpoly.eq_zero h))
  have irr : Irreducible f := by rw [show f=minpoly _ _ from mf];exact minpoly.irreducible hi
  have nozero := generic_obstruction shape.1 irr.separable (degree.trans d.symm)
    (jones_geometric_symmetric (K:=ℂ) hn).1.2 nonempty proper A pos (degree ▸ small)
  intro zero
  have h:=parameter_eval n A s (1-AdjoinSimple.gen ℂ (parameter p))
  rw [zero,atValue,eval₂_zero,generic_shift] at h
  exact nozero h.symm

#print axioms parameter_nonzero
end
end CunninghamChain.JonesEvenTrace
