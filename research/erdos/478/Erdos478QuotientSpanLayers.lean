import Erdos478AnchorQuotientBudget

/-! # Counting rational quotient labels at fixed span -/
namespace Erdos478.AnchorQuotients
open Finset
open scoped Classical
noncomputable section
variable {ℓ v : ℕ}

def Label.span : Label ℓ v → ℕ
  | .one => 0
  | .forward a | .backward a => a.h

def layer (ℓ v Q H r : ℕ) := (labels ℓ v Q H).filter (fun a => a.span=r)

theorem layer_zero (ℓ v Q H : ℕ) : layer ℓ v Q H 0={.one} := by
  ext a
  rw [layer,mem_filter,mem_labels,mem_singleton]
  cases a with
  | one => simp [Label.span,Label.Fits]
  | forward a => simp [Label.span,a.gap_pos.ne']
  | backward a => simp [Label.span,a.gap_pos.ne']

/-- At a positive fixed span, the denominator, first numerator and orientation determine the label. -/
theorem layer_card {Q H r : ℕ} (hr : 0<r) :
    (layer ℓ v Q H r).card≤2*(Q^2*H) := by
  let code : Label ℓ v → Bool×ℕ×ℕ
    | .one => (false,0,0)
    | .forward a => (true,a.q,a.x)
    | .backward a => (false,a.q,a.x)
  let T := (univ : Finset Bool) ×ˢ (Icc 1 Q ×ˢ Icc 1 (Q*H))
  have maps (a) (hm : a∈layer ℓ v Q H r) : code a∈T := by
    obtain ⟨fit,gap⟩ := mem_filter.mp hm
    rw [mem_labels] at fit
    cases a with
    | one => exact False.elim (hr.ne' gap.symm)
    | forward a | backward a =>
      exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_Icc.mpr ⟨a.base_pos,fit.1⟩,
        mem_Icc.mpr ⟨a.start_pos,fit.2.1⟩⟩⟩
  have inj : Set.InjOn code (layer ℓ v Q H r : Set (Label ℓ v)) := by
    intro a ha b hb eq
    have ga := (mem_filter.mp ha).2
    have gb := (mem_filter.mp hb).2
    cases a <;> cases b <;> simp_all [code,Label.span,Forward.ext_iff]
  have le := card_le_card_of_injOn code maps inj
  change _≤T.card at le
  simpa [T,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,pow_two] using le

theorem bounded_layers {Q H r : ℕ} :
    ((labels ℓ v Q H).filter (fun a => a.span≤r)).card≤1+2*(Q^2*H)*r := by
  let S := (labels ℓ v Q H).filter (fun a => a.span≤r)
  have sub : S⊆(range (r+1)).biUnion (layer ℓ v Q H) := by
    intro a ha
    obtain ⟨m,le⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨a.span,mem_range.mpr (by omega),mem_filter.mpr ⟨m,rfl⟩⟩
  apply (card_le_card sub).trans
  apply (card_biUnion_le).trans
  rw [sum_range_succ',layer_zero,card_singleton]
  have h := sum_le_sum (s:=range r) (fun i _ => layer_card (ℓ:=ℓ) (v:=v) (Q:=Q) (H:=H) (Nat.succ_pos i))
  simp only [sum_const,card_range,nsmul_eq_mul] at h
  change ∑ i∈range r,(layer ℓ v Q H (i+1)).card≤r*(2*(Q^2*H)) at h
  rw [Nat.mul_comm r] at h
  simpa only [Nat.succ_eq_add_one,Nat.add_comm _ 1] using Nat.add_le_add_right h 1

#print axioms layer_card
#print axioms bounded_layers
end
end Erdos478.AnchorQuotients
