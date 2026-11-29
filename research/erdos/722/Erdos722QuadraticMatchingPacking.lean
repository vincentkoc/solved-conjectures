import Erdos722OrbitTailPacking
import Erdos722QuadraticOverlapThreshold

/-! # A quadratic subline tower with all-relabel overlap of order log(v)/v -/
namespace Erdos722.BlockRefinements
open Finset Real Erdos722.RefinementPacking
noncomputable section

theorem quadratic_tower_packing (d : ℕ) (hd : 5≤d) :
    let q := 4^d
    let v := q^2+1
    ∃ F : Finset (Finset (Finset (Fin v))),
      (∀ H∈F,H.IsBlockDesign 3 5 ∧ H.card*10=v.choose 3) ∧
      (∀ H∈F,∀ K∈F,H≠K → ∀ g : Equiv.Perm (Fin v),
        ((H∩relabel g K).card:ℝ)<quadraticOverlap d*H.card) ∧
      2^(d*q^2)≤F.card := by
  let q : ℕ := 4^d
  let v := q^2+1
  have hq : 64≤q := by
    have pay := sixteen_le_power d (by omega : 3≤d)
    change 64≤4^d;omega
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨M⟩ := subline_model 2 2 d 2 (by decide) (by omega) (by decide) (by decide)
  change Model (Fin v) 3 5 (q+1) at M
  obtain ⟨half,room,ks,_⟩ := square_reserve q hq
  let C := Fin (5*(q^2/12)+1) × Bool
  have palette : Fintype.card C=2*(5*(q^2/12)+1) := by simp [C,Nat.mul_comm]
  obtain ⟨c,shape⟩ := trimmed_matching_colours M.pattern (k:=5) (r:=q^2/12) (w:=q/8)
    (by decide) M.inner.1 (five_point_replication M.inner) (by simpa only [Fintype.card_fin] using half)
  let L := 32*d*q^2
  have threshold : (Fintype.card C:ℝ)*L≤quadraticOverlap d*((M.master.card:ℝ)*M.pattern.card) := by
    rw [palette]
    exact matching_threshold hq M
  obtain ⟨F,sep,bound⟩ := M.matched_family c ks room shape (z:=1) (by norm_num)
    (quadraticOverlap_le_one d hd) threshold
  have master := quadratic_master_count (by omega : 4≤q) M
  let D := ((q/4-3).choose 2:ℝ)
  change (1+(1:ℝ))^L≤(F.card:ℝ)*(Fintype.card (Fin v)).factorial*Fintype.card C*
    (1+1/D)^((q/8)*M.master.card) at bound
  rw [Fintype.card_fin,master,show (1:ℝ)+1=2 by norm_num] at bound
  let P := (4*d+1)*v
  let fee := P+4*d+64*q^2
  have cost := bound.trans (mul_le_mul_of_nonneg_left (square_moment_cost hq) (by positivity))
  have natCost : 2^L≤F.card*v.factorial*Fintype.card C*2^(64*q^2) := by exact_mod_cast cost
  have cv : Fintype.card C≤2^(4*d) := by
    rw [palette]
    have eq : q^2=2^(4*d) := by
      dsimp [q];rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul];congr 1;ring
    exact (square_colours q (by omega)).trans_eq eq
  have perm : v.factorial≤2^P := square_perm_cost d
  have full : 2^L≤F.card*2^fee := by
    apply natCost.trans
    dsimp only [fee]
    rw [pow_add,pow_add]
    calc _ ≤ (F.card*2^P*2^(4*d))*2^(64*q^2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul
                (Nat.mul_le_mul_left F.card perm) cv)
         _ = _ := by ring
  have expRoom : d*q^2+fee≤L := quadratic_exponent_room hd (by omega)
  have lower := (Nat.pow_le_pow_right (by decide : 0<2) expRoom).trans full
  rw [pow_add] at lower
  refine ⟨F,?_,?_,Nat.le_of_mul_le_mul_right lower (pow_pos (by decide : 0<2) _)⟩
  · intro H hH
    have design := (sep.1 H hH).1
    exact ⟨design,by simpa only [Fintype.card_fin,show (5:ℕ).choose 3=10 by decide] using design_size design⟩
  · intro H hH K hK ne g
    obtain ⟨w,eq⟩ := (sep.1 H hH).2
    rw [show H.card=M.master.card*M.pattern.card from eq ▸ M.size w,Nat.cast_mul]
    exact sep.2 H hH K hK ne g

#print axioms quadratic_tower_packing
end
end Erdos722.BlockRefinements
