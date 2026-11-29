import ThetaHardyThinPairs

/-! Removing short-coordinate strips restores injectivity at every fixed square-root height. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyTrimmedInjection
open ThetaPrimitiveHardyInjection ThetaHardyThinPairs ThetaHardyExtremeCutoff ThetaExtremeHardyLabels
open ThetaDiagonal (U rep)

private lemma sign_pair {p : ℕ} [Fact p.Prime] {a b : U p} (h : liftOdd a=liftOdd b) : a=b ∨ a= -b := by
  unfold liftOdd at h
  split_ifs at h <;> first | exact Or.inl h | exact Or.inr h | exact Or.inr (neg_eq_iff_eq_neg.mp h) | exact Or.inl (neg_injective h)

theorem trimmed {p L K : ℕ} [Fact p.Prime] (kp : 0<K) (lp : L<p)
    (cap : 2*(L/K)^2<p) :
    Set.InjOn (rowIndex p) ↑((labels L) \ thin L K) := by
  rintro ⟨u,b⟩ hu ⟨v,d⟩ hv he
  have box {a c : ℕ} (hz : (a,c)∈(labels L) \ thin L K) :
      (0<a ∧ a≤L/K) ∧ (0<c ∧ c≤L/K) ∧ a.Coprime c := by
    obtain ⟨z,h⟩ := mem_sdiff.mp hz
    obtain ⟨a₁,c₁,_,_,cop,prod⟩ := spec.mp z
    have hk : K<a ∧ K<c := by simpa [thin,z,not_or] using h
    exact ⟨⟨a₁.1,(Nat.le_div_iff_mul_le kp).mpr ((Nat.mul_le_mul_left _ hk.2.le).trans prod)⟩,
      ⟨c₁.1,(Nat.le_div_iff_mul_le kp).mpr ((Nat.mul_le_mul_left _ hk.1.le).trans (by simpa [mul_comm] using prod))⟩,cop⟩
  obtain ⟨hU,hB,hcu⟩ := box hu
  obtain ⟨hV,hD,hcv⟩ := box hv
  have hHp := (Nat.div_le_self L K).trans_lt lp
  let A := liftOdd (slope p u b)
  let B := liftOdd (slope p v d)
  have ha : rep A<p := ZMod.val_lt _
  have hb : rep B<p := ZMod.val_lt _
  change p-rep A=p-rep B at he
  have heq : A=B := Units.ext (ZMod.val_injective _ (show rep A=rep B by omega))
  have h₁ := slope_mul hU.1 hB.1 (hU.2.trans_lt hHp) (hB.2.trans_lt hHp)
  have h₂ := slope_mul hV.1 hD.1 (hV.2.trans_lt hHp) (hD.2.trans_lt hHp)
  have hpos := Nat.mul_pos hU.1 hD.1
  have huD : u*d ≤ (L/K)^2 := by simpa [pow_two] using Nat.mul_le_mul hU.2 hD.2
  have hvB : v*b ≤ (L/K)^2 := by simpa [pow_two] using Nat.mul_le_mul hV.2 hB.2
  have hcross : u*d=v*b := by
    rcases sign_pair heq with h | h
    · rw [h] at h₁
      have hz : (u*d : ZMod p)=v*b := by linear_combination (b : ZMod p)*h₂-(d : ZMod p)*h₁
      rw [← Nat.cast_mul,← Nat.cast_mul] at hz
      have hh := congrArg ZMod.val hz
      rwa [ZMod.val_natCast_of_lt (by omega : u*d<p),ZMod.val_natCast_of_lt (by omega : v*b<p)] at hh
    · rw [h] at h₁
      have hz : (u : ZMod p)*d+v*b=0 := by
        push_cast at h₁
        linear_combination -(b : ZMod p)*h₂-(d : ZMod p)*h₁
      rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add] at hz
      have hh := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt (by omega : u*d+v*b<p),ZMod.val_zero] at hh
      omega
  have hbd : b ∣ d := hcu.symm.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left b v)
  have hdb : d ∣ b := hcv.symm.dvd_of_dvd_mul_left (hcross.symm ▸ dvd_mul_left d u)
  obtain rfl := Nat.dvd_antisymm hbd hdb
  have := Nat.eq_of_mul_eq_mul_right hB.1 hcross
  subst v
  rfl


end Arxiv.«2501.03234».ThetaHardyTrimmedInjection
#print axioms Arxiv.«2501.03234».ThetaHardyTrimmedInjection.trimmed
