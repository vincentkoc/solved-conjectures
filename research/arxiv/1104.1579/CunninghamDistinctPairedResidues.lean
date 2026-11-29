import CunninghamResidualRoots

/-! The forbidden residues at depths one through n are all distinct for
q > 2^(n+1). Multiplying by 2^n and translating puts them in (0,2^(n+1)). -/
namespace CunninghamChain.PairedFixedDivisor
open Finset
open scoped Classical
noncomputable section

private def rootAt {n q : ℕ} [Fact q.Prime] (t : Bool × Fin n) : ZMod q :=
  if t.1 then ((2:ZMod q)^(t.2.val+1))⁻¹-1 else 1-((2:ZMod q)^(t.2.val+1))⁻¹

private def label {n : ℕ} (t : Bool × Fin n) : ℕ :=
  if t.1 then 2^(n-(t.2.val+1)) else 2^(n+1)-2^(n-(t.2.val+1))

private theorem gap_power {n : ℕ} (i : Fin n) :
    0 < 2^(n-(i.val+1)) ∧ 2^(n-(i.val+1)) < 2^n := by
  refine ⟨by positivity,Nat.pow_lt_pow_right (by decide) ?_⟩
  have := i.isLt
  omega

private theorem labels {n : ℕ} (t : Bool × Fin n) : label t < 2^(n+1) ∧ label t ≠ 2^n := by
  obtain ⟨b,i⟩ := t
  have h := gap_power i
  cases b <;> simp [label,pow_succ] <;> omega

private theorem label_injective (n : ℕ) : Function.Injective (@label n) := by
  intro ⟨b,i⟩ ⟨c,j⟩ eq
  have hi := gap_power i
  have hj := gap_power j
  have inj := Nat.pow_right_injective (by decide : 2 ≤ 2)
  have ends : ∀ h : 2^(n-(i.val+1))=2^(n-(j.val+1)), i=j := by
    intro h
    have same := inj h
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega
  cases b <;> cases c <;> simp [label,pow_succ] at eq ⊢
  · apply ends;omega
  · omega
  · omega
  · exact ends (congrArg ((2:ℕ)^·) eq)

private theorem scaled_root {n q : ℕ} [Fact q.Prime] (big : 2 < q) (t : Bool × Fin n) :
    (2:ZMod q)^n*rootAt (q:=q) t + 2^n = (label t : ZMod q) := by
  obtain ⟨b,i⟩ := t
  have two : (2:ZMod q) ≠ 0 := by
    change ((2:ℕ) : ZMod q) ≠ 0
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) big ((ZMod.natCast_eq_zero_iff ..).mp h)
  have mul : (2:ZMod q)^(n-(i.val+1))*(2:ZMod q)^(i.val+1)=(2:ZMod q)^n := by
    rw [←pow_add,Nat.sub_add_cancel (by have := i.isLt;omega)]
  have scaled : (2:ZMod q)^n*((2:ZMod q)^(i.val+1))⁻¹=(2:ZMod q)^(n-(i.val+1)) := by
    rw [←mul,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ two),mul_one]
  have small := gap_power i
  have le : 2^(n-(i.val+1)) ≤ 2^(n+1) := by rw [pow_succ];omega
  cases b
  · change (2:ZMod q)^n*(1-((2:ZMod q)^(i.val+1))⁻¹)+2^n = ((2^(n+1)-2^(n-(i.val+1)):ℕ):ZMod q)
    rw [Nat.cast_sub le]
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    rw [pow_succ (n:=n)]
    linear_combination -scaled
  · change (2:ZMod q)^n*(((2:ZMod q)^(i.val+1))⁻¹-1)+2^n = ((2^(n-(i.val+1)):ℕ):ZMod q)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,mul_sub,mul_one,sub_add_cancel] using scaled

theorem blocked_card_exact (n q : ℕ) (qp : q.Prime) (odd : 2 < q) (big : 2^(n+1) < q) :
    (blocked n q).card=2*n := by
  classical
  let : Fact q.Prime := ⟨qp⟩
  have bounded {x y : ℕ} (a : x<q) (b : y<q) (e : (x:ZMod q)=y) : x=y :=
    ((ZMod.natCast_eq_natCast_iff ..).mp e).eq_of_lt_of_lt a b
  apply le_antisymm (blocked_card n q qp)
  have h : (univ : Finset (Bool × Fin n)).card ≤ (blocked n q).card := by
    apply card_le_card_of_injOn (@rootAt n q _)
    · intro t _
      rw [blocked,dif_pos qp]
      apply mem_erase.mpr
      constructor
      · intro zero
        have sc := scaled_root odd t
        rw [zero,mul_zero,zero_add] at sc
        have cast : ((2^n:ℕ):ZMod q)=(label t : ZMod q) := by simpa using sc
        exact (labels t).2 (bounded ((Nat.pow_le_pow_right (by decide) (Nat.le_succ n)).trans_lt big)
          ((labels t).1.trans big) cast).symm
      · obtain ⟨b,i⟩ := t
        cases b
        · exact mem_union_right _ (mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,rfl⟩)
        · exact mem_union_left _ (mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,rfl⟩)
    · intro u _ v _ same
      have lab : (label u:ZMod q)=(label v:ZMod q) := by rw [←scaled_root odd,←scaled_root odd,same]
      exact label_injective n (bounded ((labels u).1.trans big) ((labels v).1.trans big) lab)
  simpa using h

#print axioms blocked_card_exact
end
end CunninghamChain.PairedFixedDivisor
