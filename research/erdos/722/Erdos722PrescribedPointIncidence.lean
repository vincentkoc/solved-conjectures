import Erdos722SignedSteinerObstruction
import Mathlib.Data.Finset.Powerset

/-! Bounds for the blocks of a Steiner system meeting a prescribed point set. -/
namespace Erdos722.PrescribedPacking
open Finset

theorem through_small {v t k : ℕ} {H : Finset (Finset (Fin v))} (design : H.IsBlockDesign t k)
    (tk : t≤k) (S : Finset (Fin v)) (small : S.card≤t) :
    (H.filter (S⊆·)).card ≤ v^(t-S.card) := by
  have one : 1≤(k-S.card).choose (t-S.card) := Nat.choose_pos (by omega)
  have scale := Nat.mul_le_mul_right ((H.filter (S⊆·)).card) one
  rw [Nat.one_mul,IntegralDesign.flag_count design S small] at scale
  exact scale.trans ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _))

theorem through_large {v t k : ℕ} {H : Finset (Finset (Fin v))} (design : H.IsBlockDesign t k)
    (S : Finset (Fin v)) (large : t≤S.card) : (H.filter (S⊆·)).card≤1 := by
  classical
  obtain ⟨A,hA,hsize⟩ := exists_subset_card_eq large
  obtain ⟨B,hB,only⟩ := design.2 A hsize
  apply card_le_one.mpr
  intro C hC D hD
  obtain ⟨c,sc⟩ := mem_filter.mp hC
  obtain ⟨d,sd⟩ := mem_filter.mp hD
  exact (only C ⟨c,hA.trans sc⟩).trans (only D ⟨d,hA.trans sd⟩).symm

theorem many_fixed_points {v t k : ℕ} {H : Finset (Finset (Fin v))}
    (design : H.IsBlockDesign t k) (U : Finset (Fin v)) :
    (H.filter (fun B => t≤(B∩U).card)).card≤U.card.choose t := by
  classical
  let large := H.filter (fun B => t≤(B∩U).card)
  have cover (B : large) : ∃ S∈U.powersetCard t,S⊆B.val := by
    obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (mem_filter.mp B.property).2
    exact ⟨S,mem_powersetCard.mpr ⟨hs.trans inter_subset_right,hc⟩,hs.trans inter_subset_left⟩
  choose S hS inside using cover
  have inj : Function.Injective S := by
    intro B C eq
    apply Subtype.ext
    exact (design.2 (S B) (mem_powersetCard.mp (hS B)).2).unique ⟨(mem_filter.mp B.property).1,inside B⟩
      ⟨(mem_filter.mp C.property).1,eq ▸ inside C⟩
  simpa only [Fintype.card_coe,card_powersetCard] using (Fintype.card_le_of_injective
    (fun B : large => (⟨S B,hS B⟩ : U.powersetCard t)) (fun _ _ e => inj (congrArg Subtype.val e)))

#print axioms through_small
#print axioms through_large
#print axioms many_fixed_points
end Erdos722.PrescribedPacking
