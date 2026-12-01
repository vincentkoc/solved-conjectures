import CunninghamJonesTameEvenBlock
import CunninghamJonesTameSplittingClosures

/-! The tame block has the same splitting field at every fixed
dyadic valuation of the degree. For powers of two it supplies the
entire splitting field of the finite Jones polynomial. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial UniqueFactorizationMonoid IntermediateField
open scoped Classical
noncomputable section

theorem selected_block {a h d : ℕ} (hp : 0<h) (od : Odd d) :
    ∃! Q : LocalPolynomial,Q∈normalizedFactors ((finiteModel (4*a+2) (2^h*d)).map embedTwo) ∧
      (X-1:Binary)∣blockReduction Q := by
  apply finite_exact_blocks (Nat.mul_pos (by positivity) od.pos)
  apply Multiset.count_pos.mp
  change 0<binaryWeight (X-1) _
  have w := one_weight a h d od
  have high : 1<2^h := one_lt_pow₀ (by decide) hp.ne'
  omega

theorem even_block_splitting {a h d : ℕ} (hp : 0<h) (od : Odd d) {Q : LocalPolynomial}
    (member : Q∈normalizedFactors ((finiteModel (4*a+2) (2^h*d)).map embedTwo))
    (block : (X-1:Binary)∣blockReduction Q) :
    localSplitting Q=localSplitting (binomial (2^h-1)) := by
  have fm := finite_monic (m:=4*a+2) (Nat.mul_pos (by positivity : 0<2^h) od.pos)
  obtain ⟨qi,qm,_⟩ := (Polynomial.mem_normalizedFactors_iff (fm.map embedTwo).ne_zero).mp member
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero Dyadic Q (degree_pos_of_irreducible qi).ne'
  have root : z∈(Q.map (algebraMap ℚ_[2] Dyadic)).roots := by
    apply (mem_roots (qm.map _).ne_zero).mpr
    simpa only [IsRoot,eval_map_algebraMap] using hz
  obtain ⟨u,up,equal⟩ := even_block_field hp od member block root
  have odd : Odd (2^h-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have p : 0<2^k := by positivity
    rw [pow_succ];exact ⟨2^k-1,by omega⟩
  rw [minpoly.eq_of_irreducible_of_monic qi hz qm,←radical_minpoly odd up]
  exact equal_hulls equal

theorem linear_remainder {F Q : LocalPolynomial} (fm : F.Monic) (qm : Q.Monic)
    (div : Q∣F) (deg : Q.natDegree+1=F.natDegree) : ∃ c : ℚ_[2],F=(X-C c)*Q := by
  obtain ⟨D,eq⟩ := div
  have dm := qm.of_mul_monic_left (eq ▸ fm)
  rw [eq,qm.natDegree_mul dm] at deg
  have one : D.natDegree=1 := by omega
  exact ⟨-D.coeff 0,by rw [eq,mul_comm Q D,map_neg,sub_neg_eq_add,←dm.eq_X_add_C one]⟩

theorem dyadic_splitting_model (a : ℕ) {h : ℕ} (hp : 0<h) :
    localSplitting ((finiteModel (4*a+2) (2^h)).map embedTwo)=localSplitting (binomial (2^h-1)) := by
  have od : Odd 1 := by decide
  obtain ⟨Q,⟨mem,g⟩,_⟩ := selected_block (a:=a) hp od
  have field := even_block_splitting hp od mem g
  have degree := one_degree od mem g
  simp only [mul_one] at mem
  have fm := finite_monic (m:=4*a+2) (by positivity : 0<2^h)
  obtain ⟨_,qm,div⟩ := (Polynomial.mem_normalizedFactors_iff (fm.map embedTwo).ne_zero).mp mem
  have deg : ((finiteModel (4*a+2) (2^h)).map embedTwo).natDegree=2^h := by
    rw [fm.natDegree_map]
    unfold finiteModel
    rw [((jonesSumPolynomial_shape _ _).2 (by positivity)).natDegree_map,(jonesSumPolynomial_shape _ _).1]
  obtain ⟨c,eq⟩ := linear_remainder (fm.map _) qm div (degree.trans deg.symm)
  rw [eq,linear_hull c qm,field]

theorem odd_jones_splitting_model {t h : ℕ} (ot : Odd t) (hp : 0<h) :
    localSplitting (localJones t (2^h))=localSplitting (X^(2^h-1)-C 2) := by
  obtain ⟨a,eq⟩ := jones_constant_two_mod_four ot
  rw [←(finite_jones_maps t (2^h)).1,eq]
  exact dyadic_splitting_model a hp

#print axioms selected_block
#print axioms even_block_splitting
#print axioms dyadic_splitting_model
#print axioms odd_jones_splitting_model
end
end CunninghamChain.JonesFactorCounting.TameFields
