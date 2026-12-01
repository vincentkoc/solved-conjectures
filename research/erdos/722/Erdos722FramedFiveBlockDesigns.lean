import Erdos722SeventeenPointInterpolation

/-! Two canonical Steiner five-block designs realizing the fourth-point
spectrum for every compatible binary target, including 257 points. -/
namespace Erdos722.SublineInterpolation
open Matrix OnePoint SublineEmbeddings SublinePencils
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable [CharP K 2] [CharP L 2]

theorem framed_five_block_family {n : ℕ} (dv : 4∣n) (sk : Fintype.card K=16) (sl : Fintype.card L=2^n) :
    ∃ (E : Subfield K) (F : Subfield L),letI : Fintype E := Fintype.ofFinite E
                                        letI : Fintype F := Fintype.ofFinite F
                                        (design E).IsBlockDesign 3 5 ∧ (design F).IsBlockDesign 3 5 ∧
      ∀ t s : OnePoint K,t≠s → ∀ (a : GL (Fin 2) K) (b : GL (Fin 2) L),fourthPointProfile E F t s a b := by
  obtain ⟨E,F,he,hf,ed,fd,_⟩ := five_block_embedding_family (dvd_trans (by decide : 2∣4) dv) sk sl
  let : Fintype E := Fintype.ofFinite E
  let : Fintype F := Fintype.ofFinite F
  have ep : E≠⊤ := by
    intro h
    have eq : Nat.card E=Nat.card K := h ▸ Nat.card_congr (Subfield.topEquiv (K:=K)).toEquiv
    rw [he,Nat.card_eq_fintype_card,sk] at eq
    contradiction
  have ec : 2<Fintype.card E := by rw [←Nat.card_eq_fintype_card,he]; decide
  have count := prime_degree_hom_count (K:=K) (L:=L) 2 2 (d:=4) sk sl
  rw [if_pos ⟨rfl,dv⟩] at count
  obtain ⟨f⟩ := (Nat.card_pos_iff.mp (count ▸ (by decide : 0<4))).1
  exact ⟨E,F,ed,fd,fun _ _ ts a b ↦ binary_fourth_profile E F a b ts ep ec (he.trans hf.symm) sk f⟩

theorem fourth_points_into_257 (sk : Fintype.card K=16) (sl : Fintype.card L=256) :
    ∃ (E : Subfield K) (F : Subfield L),letI : Fintype E := Fintype.ofFinite E
                                        letI : Fintype F := Fintype.ofFinite F
                                        (design E).IsBlockDesign 3 5 ∧ (design F).IsBlockDesign 3 5 ∧
      ∀ t s : OnePoint K,t≠s → ∀ (a : GL (Fin 2) K) (b : GL (Fin 2) L),fourthPointProfile E F t s a b :=
  framed_five_block_family (n:=8) (by decide) sk sl

#print axioms framed_five_block_family
#print axioms fourth_points_into_257
end Erdos722.SublineInterpolation
