import FormalConjectures.Arxiv.«math.0703548».FarrellJonesConsequences
import Mathlib.Algebra.Group.Finsupp
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! The finite conjugacy-class vector behind the catalog Hattori–Stallings trace. -/

set_option pp.fullNames true

open Finset Matrix
namespace Arxiv.«math.0703548».PrimeCycles

variable {R G n : Type*} [CommRing R] [Group G] [Fintype n]

noncomputable def classVector : MonoidAlgebra R G →+ (ConjClasses G →₀ R) :=
  (Finsupp.mapDomain.addMonoidHom ConjClasses.mk).comp MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

@[simp] theorem classVector_single (g : G) (r : R) :
    classVector (MonoidAlgebra.single g r) = Finsupp.single (ConjClasses.mk g) r := by
  change Finsupp.mapDomain _ (Finsupp.single g r) = _
  exact Finsupp.mapDomain_single

theorem classVector_cyclic (a b : MonoidAlgebra R G) : classVector (a*b) = classVector (b*a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul,mul_add,hx,hy]
  | single g r =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [add_mul,mul_add,hx,hy]
    | single h s =>
      have same : ConjClasses.mk (g*h) = ConjClasses.mk (h*g) :=
        ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h,by group⟩)
      simp [MonoidAlgebra.single_mul_single,same,mul_comm r s]

noncomputable def rankVector : Matrix n n (MonoidAlgebra R G) →+ (ConjClasses G →₀ R) :=
  classVector.comp (Matrix.traceAddMonoidHom n _)

theorem rankVector_cyclic [DecidableEq n] (A B : Matrix n n (MonoidAlgebra R G)) :
    rankVector (A*B) = rankVector (B*A) := by
  classical
  change classVector (∑ i, ∑ j, A i j * B j i) = classVector (∑ j, ∑ i, B j i * A i j)
  simp only [map_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => classVector_cyclic _ _

theorem rankVector_at (A : Matrix n n (MonoidAlgebra R G)) (g : G) :
    rankVector A (ConjClasses.mk g) = matrixHattoriStallingsTraceAt A g := by
  classical
  change (classVector (∑ i, A i i)) (ConjClasses.mk g) = _
  rw [map_sum,Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro i _
  change (Finsupp.mapDomain ConjClasses.mk (A i i).coeff) (ConjClasses.mk g) = _
  rw [Finsupp.mapDomain_apply_eq_sum]
  simp [Finsupp.sum, sum_filter, ConjClasses.mk_eq_mk_iff_isConj]

#print axioms Arxiv.«math.0703548».PrimeCycles.classVector_single
#print axioms Arxiv.«math.0703548».PrimeCycles.classVector_cyclic
#print axioms Arxiv.«math.0703548».PrimeCycles.rankVector_cyclic
#print axioms Arxiv.«math.0703548».PrimeCycles.rankVector_at
end Arxiv.«math.0703548».PrimeCycles
