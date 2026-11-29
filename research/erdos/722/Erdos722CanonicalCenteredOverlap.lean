import Erdos722CenteredOverlapPacking
import Erdos722UniformCenteredError
import Erdos722CarrierPreservingPairs
import Erdos722LogarithmicMomentRank

/-! Steiner refinements with the centered lower bound, full packing size and the strict witness. -/
namespace Erdos722.BlockRefinements
open Finset Real Equiv Erdos722.RefinementPacking
noncomputable section

theorem ranked_centered_steiner (d a : ℕ) (hd : 32≤d) (ha : 1≤a) (ak : a≤tiltRank d) :
    let q := 4^d
    let v := q^2+1
    let ε := centeredError q d a
    let C : ℝ := (q-2).choose 2
    ∃ (A : Finset (Finset (Fin v))) (F : Finset (Finset (Finset (Fin v)))),
      A.IsBlockDesign 3 (q+1) ∧
      (∀ H∈F,H.IsBlockDesign 3 5 ∧ H.card*10=v.choose 3 ∧ H⊆A.biUnion (fun P => P.powersetCard 5)) ∧
      2^(16*a*d*q^2)≤F.card ∧
      (∃ H∈F,∃ K∈F,H≠K ∧ (H.card:ℝ)/C<((H∩K).card:ℝ)) ∧
      (∀ H∈F,∀ K∈F,H≠K → ∀ g : Perm (Fin v),
        let T := relabel g K
        let support := A.biUnion (fun P => P.powersetCard 5)
        ((support∩T).card:ℝ)/C-ε*(H.card/C)<((H∩T).card:ℝ) ∧
        ((H∩T).card:ℝ)<tiltedOverlap d (tiltRank d) a*H.card ∧
        (relabel g A=A → (1-ε)*(H.card/C)<((H∩T).card:ℝ) ∧ (H∩T).Nonempty)) := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let q := 4^d
  let C : ℝ := (q-2).choose 2
  let ε := centeredError q d a
  have bound := tiltRank_bounds hd
  have pos : 1≤d := by omega
  have hq : 64≤q := Nat.pow_le_pow_right (by decide : 0<4) (by omega : 3≤d)
  obtain ⟨M⟩ := subline_model 2 2 d 2 (by decide) pos (by decide) (by decide)
  change Model (Fin (q^2+1)) 3 5 (q+1) at M
  obtain ⟨F,sep,lo,many⟩ := centered_quadratic_family d _ a ha ak bound.2.1 M
  have supp (H) (h : H∈F) : H.IsBlockDesign 3 5 ∧ H⊆M.pool := by
    obtain ⟨w,eq⟩ := (sep.1 H h).2
    exact ⟨(sep.1 H h).1,eq ▸ M.blocks_in_pool w⟩
  have sz {H} (h : H∈F) : H.card=M.master.card*M.pattern.card := M.ordinary_size (supp H h).1
  have den : q+1-3=q-2 := by omega
  have whole {H} (h : H∈F) : M.fullMean=(H.card:ℝ)/C := by
    rw [Model.fullMean,←Nat.cast_mul,←sz h,den]
  have big := (quadratic_size_above_pool (q:=q) (by omega) pos ha).trans_le many
  obtain ⟨H,h,K,k',ne,hit⟩ := quadratic_critical_witness (by omega : 6≤q) M F supp big
  refine ⟨M.master,F,M.design,?_,many,⟨H,h,K,k',ne,?_⟩,?_⟩
  · intro H h
    have design := (supp H h).1
    exact ⟨design,by simpa only [Fintype.card_fin,show (5:ℕ).choose 3=10 by decide] using design_size design,
      (supp H h).2⟩
  · simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using hit
  · intro H h K k' ne g
    have low := lo H h K k' ne g
    have upper := sep.2 H h K k' ne g
    rw [Model.supportMean,whole h,den] at low
    rw [←Nat.cast_mul,←sz h] at upper
    refine ⟨low,upper,fun stable => ?_⟩
    have same := M.all_carrier_pairs sep lo h k' ne g stable
    rw [whole h] at same
    refine ⟨same,card_pos.mp ?_⟩
    have err := centered_error_half hd ha ak
    have left : 0≤(1-ε)*(H.card/C) := mul_nonneg (by dsimp only [ε,q];linarith only [err])
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    exact_mod_cast left.trans_lt same

#print axioms ranked_centered_steiner
end
end Erdos722.BlockRefinements