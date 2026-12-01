import CunninghamJonesTameBlockFields
import CunninghamJonesFactorCountFormula

/-! The factor over the binary root one has a pure tame root field
in every even degree. Its field depends only on the power of two in the degree. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial UniqueFactorizationMonoid IntermediateField
open scoped Classical
noncomputable section

theorem one_weight (a h d : ℕ) (odd : Odd d) :
    binaryWeight (X-1) ((finiteModel (4*a+2) (2^h*d)).map PadicInt.toZMod)+1=2^h := by
  let g : Binary := X-1
  change binaryWeight g _+1=2^h
  have gi : Irreducible (X-1:Binary) := by simpa using irreducible_X_sub_C (1:ZMod 2)
  have gm : (X-1:Binary).Monic := by simpa using monic_X_sub_C (1:ZMod 2)
  have neq : g ≠ X := by
    intro eq
    have v := congrArg (Polynomial.eval (0:ZMod 2)) eq
    simp [g] at v
  have mem : (X-1:Binary)∈normalizedFactors (X^d-1:Binary) := by
    apply (Polynomial.mem_normalizedFactors_iff (by simpa using X_pow_sub_C_ne_zero odd.pos (1:ZMod 2))).mpr
    refine ⟨gi,gm,?_⟩
    exact dvd_iff_isRoot.mpr (by simp [IsRoot])
  have gmemb : g∈normalizedFactors (X^d-1:Binary) := mem
  simpa only [if_pos (show g=X-1 from rfl),if_neg neq,if_pos gmemb,zero_add,mul_one] using finite_binary_weights a h d odd g

theorem one_degree {a h d : ℕ} (odd : Odd d) {Q : LocalPolynomial}
    (member : Q∈normalizedFactors ((finiteModel (4*a+2) (2^h*d)).map embedTwo))
    (block : (X-1:Binary)∣blockReduction Q) : Q.natDegree+1=2^h := by
  have jj := Nat.mul_pos (by positivity : 0<2^h) odd.pos
  have v := (finite_block_degree jj member (irreducible_X_sub_C (1:ZMod 2)) (monic_X_sub_C _) block).2
  rw [natDegree_X_sub_C,mul_one] at v
  rw [v,C_1]
  exact one_weight a h d odd

theorem value_at_one (a h d : ℕ) (big : 2≤h) :
    ‖(finiteModel (4*a+2) (2^h*d)).eval 1‖=‖(2:Dyadic)‖ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le big
  have eq : 4*a+2+2^(2+k)*d=4*(a+2^k*d)+2 := by rw [pow_add];ring
  rw [finite_eval_one,←Nat.cast_add,eq,←norm_closureMap,map_natCast,finite_constant_norm]

theorem even_block_field {a h d : ℕ} (hp : 0<h) (od : Odd d) {Q : LocalPolynomial}
    (member : Q∈normalizedFactors ((finiteModel (4*a+2) (2^h*d)).map embedTwo))
    (block : (X-1:Binary)∣blockReduction Q) {z : Dyadic}
    (root : z∈(Q.map (algebraMap ℚ_[2] Dyadic)).roots) :
    ∃ u : Dyadic,u^(2^h-1)=2 ∧ ℚ_[2]⟮z⟯=ℚ_[2]⟮u⟯ := by
  have de := one_degree od member block
  have deg : Q.natDegree=2^h-1 := by omega
  have odd : Odd Q.natDegree := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have pos : 0<2^k := by positivity
    rw [pow_succ] at de
    exact ⟨2^k-1,by omega⟩
  have jj := Nat.mul_pos (by positivity : 0<2^h) od.pos
  rw [←deg]
  by_cases big : 2≤h
  · exact block_root_field jj member block odd (value_at_one a h d big) root
  · have one : h=1 := by omega
    have gd : Q.natDegree=1 := by simpa [one] using deg
    have fm := finite_monic (m:=4*a+2) jj
    obtain ⟨qi,qm,_⟩ := (Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mp member
    have min := minpoly.eq_of_irreducible_of_monic qi
      (by simpa only [Polynomial.IsRoot,eval_map_algebraMap] using isRoot_of_mem_roots root) qm
    refine ⟨2,by rw [gd,pow_one],radical_field_eq odd (by rw [gd,pow_one]) ?_ ?_⟩
    · exact ofNat_mem _ 2
    · exact congrArg natDegree min.symm

#print axioms even_block_field
end
end CunninghamChain.JonesFactorCounting.TameFields
