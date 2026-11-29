import Erdos722QuadraticTiltSelection
import Erdos722TwoSidedDesignPacking

/-! A labelled orbit tail before the final choice of the quadratic family. -/
namespace Erdos722.BlockRefinements
open Finset Real Equiv Erdos722.RefinementPacking
noncomputable section

theorem quadratic_upper_ball {q : ℕ} (hq : 64≤q) (M : Model (Fin (q^2+1)) 3 5 (q+1))
    (L z : ℕ) {θ : ℝ} (large : ((2*(5*(q^2/12)+1):ℕ):ℝ)*L≤θ*((M.master.card:ℝ)*M.pattern.card))
    (w : M.Word) :
    ((M.orbitBall θ w).card:ℝ)*(1+(z:ℝ))^L≤Fintype.card M.Word*
      ((q^2+1).factorial*((2*(5*(q^2/12)+1):ℕ):ℝ)*(2:ℝ)^(64*q^2*z)) := by
  classical
  let C := Fin (5*(q^2/12)+1) × Bool
  have palette : Fintype.card C=2*(5*(q^2/12)+1) := by simp [C,Nat.mul_comm]
  obtain ⟨half,room,ks,_⟩ := square_reserve q hq
  obtain ⟨c,shape⟩ := trimmed_matching_colours M.pattern (k:=5) (r:=q^2/12) (w:=q/8)
    (by decide) M.inner.1 (five_point_replication M.inner) (by simpa only [Fintype.card_fin] using half)
  have threshold : (Fintype.card C:ℝ)*L≤θ*((M.master.card:ℝ)*M.pattern.card) := by rwa [palette]
  let b := Fintype.card C*((Fintype.card (Perm (Fin (q+1))):ℝ)*
    (1+(z:ℝ)/(((q/4-3).choose 2:ℕ):ℝ))^(q/8))^M.master.card
  have cost (g : Perm (Fin (q^2+1))) :
      ((M.near θ (relabel g (M.blocks w))).card:ℝ)*(1+(z:ℝ))^L≤b := by
    apply M.partition_tail c ks room shape (relabel_design (M.ordinary w) g) (Nat.cast_nonneg _)
    intro v hv
    exact_mod_cast threshold.trans (mem_filter.mp hv).2
  have size : ((M.orbitBall θ w).card:ℝ)≤∑ g : Perm (Fin (q^2+1)),((M.near θ (relabel g (M.blocks w))).card:ℝ) := by
    exact_mod_cast (card_biUnion_le (s:=(univ:Finset (Perm (Fin (q^2+1))))) (t:=fun g => M.near θ (relabel g (M.blocks w))))
  have all := mul_le_mul_of_nonneg_right size (show 0≤(1+(z:ℝ))^L by positivity)
  rw [sum_mul] at all
  have paid := all.trans (sum_le_sum (fun g _ => cost g))
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at paid
  have cancel : (Fintype.card M.Word:ℝ)=(Fintype.card (Perm (Fin (q+1))):ℝ)^M.master.card := by simp [Model.Word]
  rw [cancel]
  dsimp only [b] at paid
  rw [mul_pow,←pow_mul,palette] at paid
  rw [quadratic_master_count (by omega : 4≤q) M] at paid ⊢
  have mult := mul_le_mul_of_nonneg_left (tilted_square_moment hq z)
    (show 0≤((q^2+1).factorial:ℝ)*(2*(5*(q^2/12)+1):ℕ)*
      (Fintype.card (Perm (Fin (q+1))):ℝ)^(q*(q^2+1)) by positivity)
  linarith only [paid,mult]

#print axioms quadratic_upper_ball
end
end Erdos722.BlockRefinements