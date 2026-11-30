import CunninghamJonesFiniteBinaryBlocks
import CunninghamJonesIntegralFactorTransfer

/-! Every binary primary divisor of the finite Jones polynomial comes from a unique monic
irreducible over the dyadic field. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

def blockReduction (q : LocalPolynomial) : Binary :=
  (integralRepresentative q).map PadicInt.toZMod

theorem residue_member_above {F : DyadicPolynomial} (fm : F.Monic) {g : Binary}
    (gi : Irreducible g) (gd : g∣F.map PadicInt.toZMod) :
    ∃ q∈normalizedFactors (F.map embedTwo), g∣blockReduction q := by
  let S := normalizedFactors (F.map embedTwo)
  have eq := congrArg (Polynomial.map PadicInt.toZMod) (integral_factors_product fm)
  simp only [Polynomial.map_multiset_prod,Multiset.map_map] at eq
  have prod : (S.map blockReduction).prod=F.map PadicInt.toZMod := eq
  obtain ⟨v,hv,dv⟩ := gi.prime.exists_mem_multiset_dvd (prod ▸ gd)
  obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hv
  exact ⟨q,hq,dv⟩

theorem residue_member_below {F : DyadicPolynomial} (fm : F.Monic)
    {q : LocalPolynomial} (hq : q∈normalizedFactors (F.map embedTwo)) :
    ∃ g∈normalizedFactors (blockReduction q),g∈normalizedFactors (F.map PadicInt.toZMod) := by
  obtain ⟨eq,am,ad⟩ := integral_member fm hq
  obtain ⟨qi,_,_⟩ := (Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mp hq
  have bm : (blockReduction q).Monic := am.map _
  have pos : 0<(blockReduction q).natDegree := by
    rw [blockReduction,am.natDegree_map,←am.natDegree_map embedTwo,eq]
    exact qi.natDegree_pos
  have nz : normalizedFactors (blockReduction q)≠0 := by
    intro h
    have e := monic_factors_prod bm
    rw [h,Multiset.prod_zero] at e
    rw [←e,natDegree_one] at pos
    omega
  obtain ⟨g,hg⟩ := Multiset.exists_mem_of_ne_zero nz
  obtain ⟨gi,gm,gd⟩ := (Polynomial.mem_normalizedFactors_iff bm.ne_zero).mp hg
  exact ⟨g,hg,(Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mpr
    ⟨gi,gm,gd.trans (Polynomial.map_dvd _ ad)⟩⟩

theorem blocks_distinguish_factors {a j : ℕ} (jp : 0<j) {q r : LocalPolynomial}
    (hq : q∈normalizedFactors ((finiteModel (4*a+2) j).map embedTwo))
    (hr : r∈normalizedFactors ((finiteModel (4*a+2) j).map embedTwo))
    {g : Binary} (gi : Irreducible g) (gq : g∣blockReduction q) (gr : g∣blockReduction r) : q=r := by
  let F := finiteModel (4*a+2) j
  have fm : F.Monic := ((jonesSumPolynomial_shape _ _).2 jp).map _
  obtain ⟨qe,qm,qd⟩ := (Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mp hq
  obtain ⟨ri,rm,rd⟩ := (Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mp hr
  by_contra ne
  obtain ⟨ae,am,B,ab⟩ := integral_member fm hq
  have bm := am.of_mul_monic_left (ab ▸ fm)
  rw [ab,Polynomial.map_mul,ae] at rd
  rcases ri.prime.dvd_or_dvd rd with rq|rb
  · exact ne ((eq_of_monic_of_associated rm qm (ri.associated_of_dvd qe rq)).symm)
  obtain ⟨R,re,_,rdB⟩ := dyadic_monic_lift bm rm rb
  rw [blockReduction,representative_eq re] at gr
  have sub : integralRepresentative q * R ∣ F := by
    rw [ab]
    exact mul_dvd_mul_left _ rdB
  exact finite_no_common_factor jp sub gi gq gr

#print axioms blocks_distinguish_factors
#print axioms residue_member_above
#print axioms residue_member_below
end
end CunninghamChain.JonesFactorCounting
