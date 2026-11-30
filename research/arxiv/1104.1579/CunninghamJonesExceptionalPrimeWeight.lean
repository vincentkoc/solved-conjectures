import CunninghamJonesBalancedOrderTests
import CunninghamJonesFractionalParameterMass

/-! Summing the height-dependent order estimates over the actual exceptional parameters. -/
namespace CunninghamChain.JonesOrderGrid
open Finset Real JonesParameterGap
open scoped Classical
noncomputable section

theorem weighted_base_cover (T X : ℕ) :
    badBases T X ⊆ ((parameters T).biUnion fun t => ramified (jonesConstant t)) ∪
      ((active T).biUnion fun t => regularRow (jonesConstant t) X) := by
  intro q h
  obtain ⟨qx,t,pt,n,red⟩ := mem_filter.mp h
  by_cases rm : q ∈ ramified (jonesConstant t)
  · exact mem_union_left _ (mem_biUnion.mpr ⟨t,pt,rm⟩)
  have pr := Nat.prime_of_mem_primesLE qx
  obtain ⟨rt,lo,ot⟩ := mem_filter.mp pt
  have six := (parameter_size lo ot).1
  have tot : ¬q∣(jonesConstant t).totient := fun dv => rm (mem_union_right _ (Nat.mem_primeFactors.mpr
    ⟨pr,dv,(Nat.totient_pos.mpr (by omega : 0 < jonesConstant t)).ne'⟩))
  apply mem_union_right
  apply mem_biUnion.mpr
  refine ⟨t,mem_filter.mpr ⟨rt,lo,ot,q^n,pow_pos pr.pos _,(pr.coprime_iff_not_dvd.mpr tot).pow_left _,red⟩,?_⟩
  exact mem_filter.mpr ⟨qx,rm,n,red⟩

theorem total_base_weight {T X : ℕ} (hx : 1 ≤ X) (width : T^3 ≤ X^2) :
    (primeWeight (badBases T X):ℝ) ≤ 4*(T:ℝ)*(T+1)+608*(X:ℝ)^(6/7:ℝ)*(T:ℝ)^(5/7:ℝ) := by
  let ram := (parameters T).biUnion fun t => ramified (jonesConstant t)
  let exc := (active T).biUnion fun t => regularRow (jonesConstant t) X
  have cover : primeWeight (badBases T X) ≤ primeWeight ram+primeWeight exc :=
    (weight_mono (weighted_base_cover ..)).trans (weight_union ..)
  have rc : primeWeight ram ≤ 4*T*(T+1) := by
    apply (weight_biUnion ..).trans
    calc
      _ ≤ ∑ _t∈parameters T,4*T := by
        apply sum_le_sum
        intro t ht
        obtain ⟨rt,lo,ot⟩ := mem_filter.mp ht
        obtain ⟨_,sz,_⟩ := parameter_size lo ot
        have hi := Nat.lt_succ_iff.mp (mem_range.mp rt)
        have a := weight_factors sz
        have b := weight_factors ((Nat.totient_le _).trans sz)
        exact (weight_union ..).trans ((Nat.add_le_add a b).trans (by omega))
      _ ≤ _ := by
        have count : (parameters T).card ≤ T+1 := (card_le_card (filter_subset ..)).trans_eq (card_range _)
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left (4*T) count
  have ec : (primeWeight exc:ℝ) ≤ 152*(X:ℝ)^(6/7:ℝ)*(4*(T:ℝ)^(5/7:ℝ)) := by
    have count := weight_biUnion (active T) fun t => regularRow (jonesConstant t) X
    have real_count : (primeWeight exc:ℝ) ≤ ∑ t∈active T,(primeWeight (regularRow (jonesConstant t) X):ℝ) := by
      exact_mod_cast count
    calc
      _ ≤ _ := real_count
      _ ≤ ∑ t∈active T,152*(X:ℝ)^(6/7:ℝ)*(t:ℝ)^(5/7:ℝ) := by
        apply sum_le_sum
        intro t ht
        obtain ⟨rt,lo,ot,_⟩ := mem_filter.mp ht
        obtain ⟨six,sz,par⟩ := parameter_size lo ot
        have hi := Nat.lt_succ_iff.mp (mem_range.mp rt)
        exact balanced_row six sz par (by omega) hx ((Nat.pow_le_pow_left hi 3).trans width)
      _ ≤ _ := by rw [←mul_sum];gcongr;exact fractional_mass _
  have bound : (primeWeight (badBases T X):ℝ) ≤ (4*(T:ℝ)*(T+1))+(primeWeight exc:ℝ) := by
    exact_mod_cast cover.trans (Nat.add_le_add_right rc _)
  linarith only [bound,ec]

#print axioms total_base_weight
end
end CunninghamChain.JonesOrderGrid
