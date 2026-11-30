import ThetaInverseGraphFourthMoment

/-! Uniform fourth-moment bound along either nonzero-frequency slice of the prime Kloosterman kernel. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaKloostermanSliceMoment
open ThetaInverseGraphCollisions (U Pair fiber)
open ThetaReciprocalCutoff (kloosterman)
variable {p : ℕ} [Fact p.Prime]

lemma scale (a b : ZMod p) (d : U p) : kloosterman a (b*d.val)=kloosterman (d.val*a) b := by
  unfold kloosterman
  rw [←Equiv.sum_comp (Equiv.mulLeft d) (fun x : U p => ZMod.stdAddChar (a*x.val+(b*d.val)*(↑(x⁻¹):ZMod p)))]
  apply sum_congr rfl
  intro x _
  congr 1
  change a*(d*x).val+(b*d.val)*(↑((d*x)⁻¹):ZMod p)=(d.val*a)*x.val+b*(↑(x⁻¹):ZMod p)
  simp only [Units.val_mul,Units.val_inv_eq_inv_val,mul_inv_rev]
  field_simp [d.ne_zero,x.ne_zero]

def slice (b : ZMod p) := ∑ a : ZMod p,‖kloosterman a b‖^4

lemma same {b : ZMod p} (nz : b≠0) : slice b=slice (1:ZMod p) := by
  let d := Units.mk0 b nz
  have eq (a : ZMod p) : kloosterman a b=kloosterman (b*a) 1 := by
    simpa only [d,Units.val_mk0,one_mul] using scale a 1 d
  unfold slice
  simp_rw [eq]
  exact Equiv.sum_comp (Equiv.mulLeft₀ b nz) (fun a => ‖kloosterman a 1‖^4)

theorem original {b : ZMod p} (nz : b≠0) : ∑ a : ZMod p,‖kloosterman a b‖^4≤3*(p:ℝ)^3 := by
  change slice b≤_
  rw [same nz]
  have q : 0<(p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have count : ((univ.erase (0:ZMod p)).card:ℝ)=(p:ℝ)-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card,Nat.cast_sub (Fact.out : p.Prime).one_le,Nat.cast_one]
  have all : ∑ t : ZMod p,slice t=(p:ℝ)^2*∑ v : Pair p,((fiber v).card:ℝ) := by
    unfold slice
    rw [sum_comm]
    exact ThetaInverseGraphFourthMoment.total_moment
  have ub : (∑ v : Pair p,((fiber v).card:ℝ))≤3*((p:ℝ)-1)^2 := by
    rw [←Nat.cast_one (R:=ℝ),←Nat.cast_sub (Fact.out : p.Prime).one_le]
    exact_mod_cast ThetaInverseGraphCollisions.energy (p:=p)
  have lo : ((p:ℝ)-1)*slice (1:ZMod p)≤∑ t : ZMod p,slice t := by
    rw [←sum_erase_add _ _ (mem_univ (0:ZMod p)),sum_congr (s₁:=(univ.erase (0:ZMod p))) rfl (fun t ht => same (mem_erase.mp ht).1),sum_const,nsmul_eq_mul,count]
    exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => by positivity))
  rw [all] at lo
  have L := lo.trans (mul_le_mul_of_nonneg_left ub (sq_nonneg _))
  apply (mul_le_mul_iff_right₀ q).mp
  nlinarith only [L,mul_nonneg (sq_nonneg (p:ℝ)) q.le]

end Arxiv.«2501.03234».ThetaKloostermanSliceMoment
#print axioms Arxiv.«2501.03234».ThetaKloostermanSliceMoment.original
