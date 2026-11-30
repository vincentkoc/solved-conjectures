import CunninghamJonesFiniteBlockCorrespondence
import CunninghamJonesFiniteRootBounds
import CunninghamJonesDyadicBlockMultiplicities
import CunninghamJonesPrimaryPowerIdentity

/-! The dyadic irreducible factors of the finite Jones polynomial are in bijection with
its distinct binary irreducible factors. Their degrees are the full primary block degrees. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

theorem finite_block_degree {a j : ℕ} (jp : 0<j) {q : LocalPolynomial}
    (hq : q∈normalizedFactors ((finiteModel (4*a+2) j).map embedTwo)) {g : Binary}
    (gi : Irreducible g) (gm : g.Monic) (div : g∣blockReduction q) :
    let e := binaryWeight g ((finiteModel (4*a+2) j).map PadicInt.toZMod)
    blockReduction q=g^e ∧ q.natDegree=e*g.natDegree := by
  let F := finiteModel (4*a+2) j
  have fm : F.Monic := finite_monic jp
  obtain ⟨qi,_,_⟩ := (Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mp hq
  obtain ⟨eq,am,ad⟩ := integral_member fm hq
  obtain ⟨B,ab⟩ := ad
  have bm := am.of_mul_monic_left (ab ▸ fm)
  have bd := finite_divisor_bounded jp (show integralRepresentative q∣F from ⟨B,ab⟩)
  have eqr := primary_power_identity am bm (by rwa [eq]) bd gi gm div
    (finite_factor_reductions_coprime jp (a:=a) ab.symm.dvd)
  rw [←ab] at eqr
  refine ⟨eqr,?_⟩
  have deg := congrArg natDegree eqr
  rw [am.natDegree_map,natDegree_pow] at deg
  rw [←eq,am.natDegree_map]
  simpa only [binaryWeight,F,Nat.mul_comm] using deg

theorem finite_exact_blocks {a j : ℕ} (jp : 0<j) {g : Binary}
    (hg : g∈normalizedFactors ((finiteModel (4*a+2) j).map PadicInt.toZMod)) :
    ∃! q : LocalPolynomial, q∈normalizedFactors ((finiteModel (4*a+2) j).map embedTwo) ∧
      g∣blockReduction q := by
  have fm := finite_monic (m:=4*a+2) jp
  obtain ⟨gi,_,gd⟩ := (Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mp hg
  obtain ⟨q,hq,gq⟩ := residue_member_above fm gi gd
  exact ⟨q,⟨hq,gq⟩,fun r hr => blocks_distinguish_factors jp hr.1 hq gi hr.2 gq⟩

theorem finite_unique_residue {a j : ℕ} (jp : 0<j) {q : LocalPolynomial}
    (hq : q∈normalizedFactors ((finiteModel (4*a+2) j).map embedTwo)) :
    ∃! g : Binary, g∈normalizedFactors ((finiteModel (4*a+2) j).map PadicInt.toZMod) ∧
      g∣blockReduction q := by
  have fm := finite_monic (m:=4*a+2) jp
  obtain ⟨eq,am,ad⟩ := integral_member fm hq
  obtain ⟨qi,_,_⟩ := (Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mp hq
  obtain ⟨g,hg,hF⟩ := residue_member_below fm hq
  obtain ⟨gi,gm,gd⟩ := (Polynomial.mem_normalizedFactors_iff (am.map _).ne_zero).mp hg
  refine ⟨g,⟨hF,gd⟩,?_⟩
  intro h hh
  obtain ⟨hi,hm,_⟩ := (Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mp hh.1
  exact primary_residue_unique am (by rwa [eq]) (finite_divisor_bounded jp ad) hi gi hm gm hh.2 gd

theorem finite_local_squarefree {a j : ℕ} (jp : 0<j) :
    Squarefree ((finiteModel (4*a+2) j).map embedTwo) := by
  let F := finiteModel (4*a+2) j
  have fm : F.Monic := finite_monic jp
  apply (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero (fm.map _).ne_zero).mpr
  intro x xi xx
  let q := normalize x
  have qa : Associated q x := normalize_associated _
  have qi : Irreducible q := qa.irreducible_iff.mpr xi
  have qm : q.Monic := monic_normalize xi.ne_zero
  have qq : q*q∣F.map embedTwo := (mul_dvd_mul qa.dvd qa.dvd).trans xx
  have hq := (Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mpr
    ⟨qi,qm,(dvd_mul_right _ _).trans qq⟩
  obtain ⟨eq,am,_⟩ := integral_member fm hq
  obtain ⟨g,hg,_⟩ := residue_member_below fm hq
  obtain ⟨gi,_,gd⟩ := (Polynomial.mem_normalizedFactors_iff (am.map _).ne_zero).mp hg
  have sub : integralRepresentative q*integralRepresentative q∣F :=
    fm.dvd_of_fraction_map_dvd_fraction_map (K:=ℚ_[2]) (am.mul am) (by
      change (integralRepresentative q*integralRepresentative q).map embedTwo∣F.map embedTwo
      rw [Polynomial.map_mul,eq];exact qq)
  exact finite_no_common_factor jp sub gi gd gd

#print axioms finite_block_degree
#print axioms finite_exact_blocks
#print axioms finite_unique_residue
#print axioms finite_local_squarefree
end
end CunninghamChain.JonesFactorCounting
