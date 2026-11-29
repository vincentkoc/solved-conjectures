import ThetaHardyFareyEstimate
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Small primitive coordinates for every nonzero slope, with either orientation. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaSmallHardySlope
open ThetaDiagonal (U rep)

def represents {p : ℕ} (a : U p) (u v : ℕ) : Prop :=
  (a : ZMod p)*v=u ∨ (a : ZMod p)*v=-(u : ZMod p)

private lemma reduce {p u v : ℕ} [Fact p.Prime] (a : U p) (hu : 0<u) (hv : 0<v) (hvp : v<p)
    (hr : represents a u v) : ∃ i j : ℕ, 0 < i ∧ i ≤ u ∧ 0 < j ∧ j ≤ v ∧ i.Coprime j ∧ represents a i j := by
  obtain ⟨g,i,j,hg,hc,h₁,h₂⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left v hu)
  have hi : 0 < i := by
    by_contra! hz
    rw [show i=0 by omega,zero_mul] at h₁
    omega
  have hj : 0 < j := by
    by_contra! hz
    rw [show j=0 by omega,zero_mul] at h₂
    omega
  have hgu : g<p := (h₂ ▸ Nat.le_mul_of_pos_left g hj).trans_lt hvp
  have hgz : (g : ZMod p)≠0 := by
    intro hh
    have he := congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt hgu,ZMod.val_zero] at he
    omega
  refine ⟨i,j,hi,h₁ ▸ Nat.le_mul_of_pos_right i hg,hj,h₂ ▸ Nat.le_mul_of_pos_right j hg,hc,?_⟩
  unfold represents at hr ⊢
  rw [h₁,h₂,Nat.cast_mul,Nat.cast_mul,← mul_assoc,← neg_mul] at hr
  exact hr.imp (fun h => mul_right_cancel₀ hgz h) (fun h => mul_right_cancel₀ hgz h)

theorem exists_pair {p : ℕ} [Fact p.Prime] (a : U p) :
    ∃ u v : ℕ, 0<u ∧ u ≤ p.sqrt ∧ 0<v ∧ v ≤ p.sqrt ∧ u.Coprime v ∧ represents a u v := by
  have hprime : p.Prime := Fact.out
  have hN : 0<p.sqrt := Nat.sqrt_pos.mpr hprime.pos
  let ξ : ℝ := (rep a : ℝ)/p
  obtain ⟨v,hv,hvN,hξ⟩ := exists_nat_abs_mul_sub_round_le ξ hN
  let n : ℤ := round ((v : ℝ)*ξ)
  let z : ℤ := v*(rep a : ℤ)-n*p
  have hpR : (0 : ℝ)<p := Nat.cast_pos.mpr hprime.pos
  have hvp := hvN.trans_lt (Nat.sqrt_lt_self hprime.one_lt)
  have hnz : (v : ZMod p)≠0 := by
    intro h
    have h := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hvp,ZMod.val_zero] at h
    omega
  have hmod : (z : ZMod p)=(a : ZMod p)*v := by
    dsimp [z]
    push_cast
    simp [ThetaDiagonal.rep,mul_comm]
  have hn : z≠0 := by
    intro h
    rw [h,Int.cast_zero] at hmod
    exact mul_ne_zero a.ne_zero hnz hmod.symm
  have he : (z : ℝ)=((v : ℝ)*ξ-n)*p := by
    dsimp only [z,ξ]
    push_cast
    field_simp
  have hAbs : (z.natAbs : ℝ)=|(z : ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  change |(v : ℝ)*ξ-(n : ℝ)| ≤ 1/((p.sqrt : ℝ)+1) at hξ
  have hb : (z.natAbs : ℝ) ≤ (p : ℝ)/((p.sqrt : ℝ)+1) := by
    rw [hAbs,he,abs_mul,abs_of_nonneg hpR.le]
    simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using (mul_le_mul_of_nonneg_right hξ hpR.le)
  have hsq : (p : ℝ) < ((p.sqrt : ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' p
  have hbound : (p : ℝ)/((p.sqrt : ℝ)+1)<(p.sqrt : ℝ)+1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hsq]
  have hsmall : z.natAbs ≤ p.sqrt := by
    have h : z.natAbs<p.sqrt+1 := by exact_mod_cast hb.trans_lt hbound
    omega
  have hr : represents a z.natAbs v := by
    rcases le_or_gt 0 z with h | h
    · left
      have hi : (z.natAbs : ℤ)=z := by rw [Int.natCast_natAbs,abs_of_nonneg h]
      have hh := congrArg (fun i : ℤ => (i : ZMod p)) hi
      simpa using hmod.symm.trans hh.symm
    · right
      have hi : -(z.natAbs : ℤ)=z := by rw [Int.natCast_natAbs,abs_of_neg h,neg_neg]
      have hh := congrArg (fun i : ℤ => (i : ZMod p)) hi
      simpa using hmod.symm.trans hh.symm
  obtain ⟨i,j,hi,hiu,hj,hjv,hc,h⟩ := reduce a (Int.natAbs_pos.mpr hn) hv hvp hr
  exact ⟨i,j,hi,hiu.trans hsmall,hj,hjv.trans hvN,hc,h⟩

#print axioms exists_pair
end Arxiv.«2501.03234».ThetaSmallHardySlope
