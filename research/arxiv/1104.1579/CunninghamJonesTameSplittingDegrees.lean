import CunninghamJonesTameBinomialHull
import CunninghamJonesTameCyclotomicRadical
import CunninghamJonesMersenneOrder

/-! Exact degrees of the tame splitting field and, in power-of-two
degree, of the entire finite Jones splitting field over the dyadics. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField Module UniqueFactorizationMonoid
open scoped Classical
noncomputable section

theorem binomial_splitting_degree {e : ℕ} (odd : Odd e) :
    finrank ℚ_[2] (localSplitting (binomial e))=orderOf (2:ZMod e)*e := by
  let : NeZero (e:Dyadic) := ⟨Nat.cast_ne_zero.mpr odd.pos.ne'⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (cyclotomic e Dyadic) (degree_cyclotomic_pos e Dyadic odd.pos).ne'
  have prim : IsPrimitiveRoot z e := isRoot_cyclotomic_iff.mp hz
  obtain ⟨u,root⟩ := IsAlgClosed.exists_pow_nat_eq (2:Dyadic) odd.pos
  rw [radical_hull odd.pos prim root]
  change finrank ℚ_[2] (ℚ_[2]⟮z⟯⟮u⟯)=_
  have zi := Algebra.IsIntegral.isIntegral (R:=ℚ_[2]) z
  have ui : IsIntegral ℚ_[2]⟮z⟯ u := (Algebra.IsIntegral.isIntegral (R:=ℚ_[2]) u).tower_top
  obtain ⟨A,am,aq,_,degree⟩ := cyclotomic_residue odd prim
  rw [←Module.finrank_mul_finrank ℚ_[2] ℚ_[2]⟮z⟯,adjoin.finrank zi,adjoin.finrank ui,
    relative_radical_minpoly odd prim root,natDegree_X_pow_sub_C,←aq,am.natDegree_map,degree]

theorem mersenne_splitting_degree {h : ℕ} (hp : 0<h) :
    finrank ℚ_[2] (localSplitting (binomial (2^h-1)))=h*(2^h-1) := by
  have odd : Odd (2^h-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have p : 0<2^k := by positivity
    rw [pow_succ];exact ⟨2^k-1,by omega⟩
  rw [binomial_splitting_degree odd,order_two_mersenne hp]

theorem even_block_splitting_degree {a h d : ℕ} (hp : 0<h) (od : Odd d) {Q : LocalPolynomial}
    (member : Q∈normalizedFactors ((finiteModel (4*a+2) (2^h*d)).map embedTwo))
    (block : (X-1:Binary)∣blockReduction Q) :
    finrank ℚ_[2] (localSplitting Q)=h*(2^h-1) := by
  rw [even_block_splitting hp od member block,mersenne_splitting_degree hp]

theorem dyadic_jones_splitting_degree (a : ℕ) {h : ℕ} (hp : 0<h) :
    finrank ℚ_[2] (localSplitting ((finiteModel (4*a+2) (2^h)).map embedTwo))=h*(2^h-1) := by
  rw [dyadic_splitting_model a hp,mersenne_splitting_degree hp]

theorem odd_jones_splitting_degree {t h : ℕ} (ot : Odd t) (hp : 0<h) :
    finrank ℚ_[2] (localSplitting (localJones t (2^h)))=h*(2^h-1) := by
  rw [odd_jones_splitting_model ot hp]
  exact mersenne_splitting_degree hp

#print axioms binomial_splitting_degree
#print axioms even_block_splitting_degree
#print axioms dyadic_jones_splitting_degree
#print axioms odd_jones_splitting_degree
end
end CunninghamChain.JonesFactorCounting.TameFields
