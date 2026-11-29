import Green53RankWeightTransitions
import Green53OrderedTypeLabels
import Green53ErasurePositionExchange
import Green53MaskCoordinateInvariance

/-! # A balanced triangular model with exact weights for every observed type pattern -/

open scoped Pointwise

open Green53QuadraticProfiles Green53ColourProducts
open scoped Classical
namespace Green53MaskSpectrum

local notation "F" => ZMod 2
variable {U V : Type*} [Fintype U] [Fintype V] [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V]

structure MaskModel (d : ℕ) (U V : Type*) [Fintype U] [Fintype V] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] extends BalancedModel U V where
  tag : V→ℕ
  bounded : ∀ v,tag v≤d
  order : Nat.card V=2^(d+1)
  fibres : ∀ i,i≤d → Nat.card {v // tag v=i}=if i=0 then 2 else 2^i
  law : ∀ Y,seen tag Y 0=true → ∀ g,spectrum_weight value Y g=rank_schedule 2 (type_flags d tag Y) g 1

def old_tag_fibre (d : ℕ) (tag : V→ℕ) {i : ℕ} (hi : i≤d) :
    {p : F × V // higher_type d tag p=i} ≃ {v // tag v=i} where
  toFun p := ⟨p.val.2,by
    have eq' := p.property
    by_cases h : p.val.1=0
    · simpa [higher_type,h] using eq'
    · simp [higher_type,h] at eq'
      omega⟩
  invFun v := ⟨(0,v.val),by simpa [higher_type] using v.property⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    by_contra! h
    have eq' := p.property
    simp [higher_type,Ne.symm h] at eq'
    omega
  right_inv _ := rfl

def newest_tag_fibre (d : ℕ) (tag : V→ℕ) (bound : ∀ v,tag v≤d) :
    {p : F × V // higher_type d tag p=d+1} ≃ V where
  toFun p := p.val.2
  invFun v := ⟨(1,v),by simp [higher_type]⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    rcases (show ∀ a : F,a=0 ∨ a=1 from by decide) p.val.1 with h|h
    · have eq' := p.property
      simp [higher_type,h] at eq'
      have cap := bound p.val.2
      omega
    · exact h.symm
  right_inv _ := rfl

noncomputable def extend_mask {d : ℕ} (E : MaskModel d U V) : MaskModel (d+1) (F × (V × U)) (F × V) where
  toBalancedModel := extend_balanced E.toBalancedModel
  tag := higher_type d E.tag
  bounded p := by unfold higher_type;split_ifs; exacts [(E.bounded _).trans (Nat.le_succ _),le_rfl]
  order := by rw [Nat.card_prod,Nat.card_zmod,E.order,pow_succ (2:ℕ) (d+1),Nat.mul_comm]
  fibres i le := by
    by_cases old : i≤d
    · rw [Nat.card_congr (old_tag_fibre d E.tag old),E.fibres i old]
    · obtain rfl : i=d+1 := by omega
      rw [Nat.card_congr (newest_tag_fibre d E.tag E.bounded),E.order,if_neg (by omega)]
  law Y zero g := by
    rw [old_seen d E.tag Y (Nat.zero_le _)] at zero
    have hit : (old_section Y).Nonempty := by
      obtain ⟨v,hv,_⟩ : ∃ v∈old_section Y,E.tag v=0 := by simpa [seen] using zero
      exact ⟨v,hv⟩
    change spectrum_weight (selector_map E.value) Y g=_
    rw [weight_selection_eq _ _ _ (full_type_selection E.value Y) g,
      section_weight E.toBalancedModel _ hit (new_section Y),E.law _ zero,
      higher_flags d E.tag E.bounded Y,schedule_append]
    rw [E.order]
    simp [rank_schedule,type_flags,pow_succ,Nat.mul_comm]

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.MaskModel
#print axioms Green53MaskSpectrum.old_tag_fibre
#print axioms Green53MaskSpectrum.newest_tag_fibre
#print axioms Green53MaskSpectrum.extend_mask
