import Mathlib

/-! A faithful four- or five-letter action containing an element of order
divisible by four cannot have alternating image. -/
namespace CunninghamChain.QuinticRunge
open Equiv.Perm Subgroup
noncomputable section

private theorem even_four : ∀ g : Equiv.Perm (Fin 4),g∈alternatingGroup (Fin 4) → g^30=1 := by
  change ∀ g : Equiv.Perm (Fin 4),sign g=1 → g^30=1
  decide +kernel
set_option maxRecDepth 30000 in
private theorem even_five : ∀ g : Equiv.Perm (Fin 5),g∈alternatingGroup (Fin 5) → g^30=1 := by
  change ∀ g : Equiv.Perm (Fin 5),sign g=1 → g^30=1
  decide +kernel

private theorem full_index {G : Type*} [Group G] [Finite G] {n : ℕ} [NeZero n]
    (h : G →* Equiv.Perm (Fin n)) (inj : Function.Injective h)
    (large : n.factorial ≤ 2*Nat.card G)
    (ev : ∀ g : Equiv.Perm (Fin n),g∈alternatingGroup (Fin n) → g^30=1)
    {s : G} (four : 4∣orderOf s) : Function.Surjective h := by
  classical
  have card : Nat.card h.range=Nat.card G :=
    (Nat.card_congr (Equiv.ofBijective h.rangeRestrict ⟨fun _ _ eq => inj (congrArg Subtype.val eq),h.rangeRestrict_surjective⟩)).symm
  have ambient : Nat.card (Equiv.Perm (Fin n))=n.factorial := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  have prod := h.range.index_mul_card
  rw [card,ambient] at prod
  have low : h.range.index ≤ 2 := Nat.le_of_mul_le_mul_right (prod.trans_le large) Nat.card_pos
  have one : h.range.index=1 := by
    have pos := h.range.index_ne_zero_of_finite
    by_contra ne
    have two : h.range.index=2 := by omega
    have alt := Equiv.Perm.eq_alternatingGroup_of_index_eq_two two
    have member : h s∈alternatingGroup (Fin n) := alt ▸ (show h s∈h.range from ⟨_,rfl⟩)
    have dv := orderOf_dvd_of_pow_eq_one (ev _ member)
    rw [orderOf_injective h inj] at dv
    exact (by decide : ¬4∣30) (four.trans dv)
  exact MonoidHom.range_eq_top.mp (Subgroup.index_eq_one.mp one)

theorem full_four_action {G α : Type*} [Group G] [Finite G] [Fintype α]
    (degree : Fintype.card α=4) (h : G →* Equiv.Perm α) (inj : Function.Injective h)
    (three : 3∣Nat.card G) {s : G} (four : 4∣orderOf s) : Function.Bijective h := by
  classical
  let e := Fintype.equivFinOfCardEq degree
  let k := e.permCongrHom.toMonoidHom.comp h
  have dv := (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd three (four.trans (orderOf_dvd_natCard s))
  have lo := Nat.le_of_dvd Nat.card_pos dv
  have sur := full_index k (e.permCongrHom.injective.comp inj) (by change 24≤2*Nat.card G;omega) even_four four
  refine ⟨inj,fun y => ?_⟩
  obtain ⟨x,hx⟩ := sur (e.permCongrHom y)
  exact ⟨x,e.permCongrHom.injective hx⟩

theorem full_five_action {G α : Type*} [Group G] [Finite G] [Fintype α]
    (degree : Fintype.card α=5) (h : G →* Equiv.Perm α) (inj : Function.Injective h)
    (three : 3∣Nat.card G) (five : 5∣Nat.card G) {s : G} (four : 4∣orderOf s) : Function.Bijective h := by
  classical
  let e := Fintype.equivFinOfCardEq degree
  let k := e.permCongrHom.toMonoidHom.comp h
  have d₁ := (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd three (four.trans (orderOf_dvd_natCard s))
  have d₂ := (by decide : Nat.Coprime 12 5).mul_dvd_of_dvd_of_dvd d₁ five
  have lo := Nat.le_of_dvd Nat.card_pos d₂
  have sur := full_index k (e.permCongrHom.injective.comp inj) (by change 120≤2*Nat.card G;omega) even_five four
  refine ⟨inj,fun y => ?_⟩
  obtain ⟨x,hx⟩ := sur (e.permCongrHom y)
  exact ⟨x,e.permCongrHom.injective hx⟩

#print axioms full_four_action
#print axioms full_five_action
end
end CunninghamChain.QuinticRunge
