import CunninghamJonesFiniteDyadicDegrees
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! The degree-minus-one factor of a dyadic-degree Jones polynomial over the dyadic rationals. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

theorem dyadic_complement (a : ℕ) {h : ℕ} (positive : 0<h) :
    ∃ c : ℚ_[2], ∃ Q : LocalPolynomial, Q.Monic ∧ Irreducible Q ∧ Q.natDegree+1=2^h ∧
      (jonesSumPolynomial (4*a+2) (2^h)).map (Int.castRingHom ℚ_[2])=(X-C c)*Q := by
  let F := finiteModel (4*a+2) (2^h)
  have pp : 0<2^h := by positivity
  have fm : F.Monic := finite_monic pp
  let g : Binary := X-1
  have gm : g.Monic := by simpa [g] using monic_X_sub_C (1:ZMod 2)
  have gi : Irreducible g := by simpa [g] using irreducible_X_sub_C (1:ZMod 2)
  have neq : g≠X := by
    intro he
    have v := congrArg (Polynomial.eval (0:ZMod 2)) he
    simp [g] at v
  have inbase : g∈normalizedFactors (X^(1:ℕ)-1:Binary) := by
    simp [g,normalizedFactors_irreducible gi,gm.normalize_eq_self]
  have wt : binaryWeight g (F.map PadicInt.toZMod)+1=2^h := by
    have w := finite_binary_weights a h 1 (by decide) g
    simpa only [mul_one,if_pos (show g=X-1 from rfl),if_neg neq,if_pos inbase,zero_add,F] using w
  have gt : 1<2^h := one_lt_pow₀ (by decide) positive.ne'
  have member : g∈normalizedFactors (F.map PadicInt.toZMod) := by
    apply Multiset.count_pos.mp
    change 0<binaryWeight g (F.map PadicInt.toZMod)
    omega
  obtain ⟨Q,⟨hq,hg⟩,_⟩ := finite_exact_blocks pp member
  have deg := (finite_block_degree pp hq gi gm hg).2
  have gd : g.natDegree=1 := by simpa [g] using natDegree_X_sub_C (1:ZMod 2)
  rw [gd,mul_one] at deg
  have linear : Q.natDegree+1=2^h := deg ▸ wt
  obtain ⟨qi,qm,D,eq⟩ := (Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mp hq
  have dm := qm.of_mul_monic_left (eq ▸ fm.map embedTwo)
  have fd : (F.map embedTwo).natDegree=2^h := by
    rw [fm.natDegree_map]
    change ((jonesSumPolynomial (4*a+2) (2^h)).map _).natDegree=_
    rw [((jonesSumPolynomial_shape _ _).2 pp).natDegree_map,(jonesSumPolynomial_shape _ _).1]
  rw [eq,qm.natDegree_mul dm] at fd
  have dd : D.natDegree=1 := by omega
  refine ⟨-D.coeff 0,Q,qm,qi,linear,?_⟩
  have maps : embedTwo.comp (Int.castRingHom ℤ_[2])=Int.castRingHom ℚ_[2] := Subsingleton.elim _ _
  rw [←maps,←map_map]
  change F.map embedTwo=_
  rw [eq,mul_comm Q D,map_neg,sub_neg_eq_add]
  exact congrArg (·*Q) (dm.eq_X_add_C dd)


#print axioms dyadic_complement
end
end CunninghamChain.JonesFactorCounting
