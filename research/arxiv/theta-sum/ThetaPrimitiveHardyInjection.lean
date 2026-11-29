import ThetaHardyExtremeCutoff

/-! Primitive reduced fractions label distinct extreme original Hardy rows. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaPrimitiveHardyInjection
open ThetaHardyExtremeCutoff ThetaExtremeHardyLabels
open ThetaDiagonal (U rep)

lemma spec {H u b : ℕ} : (u,b) ∈ labels H ↔
    (1 ≤ u ∧ u ≤ H) ∧ (1 ≤ b ∧ b ≤ H) ∧ u%2=1 ∧ b%2=1 ∧ u.Coprime b ∧ u*b ≤ H := by
  simp only [labels,mem_filter,mem_product,mem_Icc,and_assoc]

lemma slope_mul {p u b : ℕ} [Fact p.Prime] (hu : 0<u) (hb : 0<b) (hup : u<p) (hbp : b<p) :
    (slope p u b : ZMod p)*(b : ZMod p)=u := by
  rw [← unit_coe hu hup,← unit_coe hb hbp]
  change ((unit p u/unit p b : U p) * unit p b : ZMod p) = _
  simp

private lemma sign_pair {p : ℕ} [Fact p.Prime] {a b : U p} (h : liftOdd a=liftOdd b) : a=b ∨ a= -b := by
  unfold liftOdd at h
  split_ifs at h <;> first | exact Or.inl h | exact Or.inr h | exact Or.inr (neg_eq_iff_eq_neg.mp h) | exact Or.inl (neg_injective h)

theorem injective_of_small {p H : ℕ} [Fact p.Prime] (hHp : H<p) (hcap : 2*H^2<p) :
    Set.InjOn (rowIndex p) (labels H) := by
  rintro ⟨u,b⟩ hu ⟨v,d⟩ hv he
  obtain ⟨hU,hB,_,_,hcu,_⟩ := spec.mp hu
  obtain ⟨hV,hD,_,_,hcv,_⟩ := spec.mp hv
  let A := liftOdd (slope p u b)
  let B := liftOdd (slope p v d)
  have ha : rep A<p := ZMod.val_lt _
  have hb : rep B<p := ZMod.val_lt _
  change p-rep A=p-rep B at he
  have heq : A=B := Units.ext (ZMod.val_injective _ (show rep A=rep B by omega))
  have h₁ := slope_mul hU.1 hB.1 (hU.2.trans_lt hHp) (hB.2.trans_lt hHp)
  have h₂ := slope_mul hV.1 hD.1 (hV.2.trans_lt hHp) (hD.2.trans_lt hHp)
  have hpos := Nat.mul_pos hU.1 hD.1
  have huD : u*d ≤ H^2 := by simpa [pow_two] using Nat.mul_le_mul hU.2 hD.2
  have hvB : v*b ≤ H^2 := by simpa [pow_two] using Nat.mul_le_mul hV.2 hB.2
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

theorem injective {p H : ℕ} [Fact p.Prime] (hH : eligible p H) :
    Set.InjOn (rowIndex p) (labels H) := by
  have hcap : 2*H^2<p := by
    have hh := hH.2.2
    have hc : 1 ≤ cost p := by unfold cost;omega
    have hw := Nat.mul_le_mul_right ((H+1)*(2*H+1)) hc
    nlinarith only [hh,hw,Nat.zero_le H]
  exact injective_of_small (hH.2.1.trans_lt (Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt)) hcap

#print axioms injective_of_small
#print axioms injective
end Arxiv.«2501.03234».ThetaPrimitiveHardyInjection
