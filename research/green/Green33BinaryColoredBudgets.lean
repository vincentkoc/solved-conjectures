import Green33BinarySyndromeTransport
import Green33FiniteColorRefinement
import Green33WuBinarySeed

/-! A finite recurrence for Wu's seed. Half the binary dimension is t. -/

open Finset

namespace Green33BinaryDirections

/-- A binary two-basis in dimension 2t with the 51/32 coefficient and a
palette of c colours separating witnesses to every nonzero sum. -/
def Budget (t c : ℕ) : Prop :=
  ∃ S : Finset (Cube (2*t)), ∃ f : Cube (2*t) → Fin c,
    32*S.card=51*2^t ∧ Rainbow S f

theorem initial : Budget 5 11 :=
  ⟨Wu.seed,Wu.color,by rw [Wu.seed_size];decide,Wu.complete⟩

theorem grow_budget {t c : ℕ} (h : Budget t c) {m : ℕ} (pos : 0 < m)
    (colors : c ≤ 2^m+1) (capacity : m ≤ t) : Budget (t+m) (c+(2^m+1)) := by
  classical
  let K := GaloisField 2 m
  let _ : Fintype K := Fintype.ofFinite K
  have ksize : Fintype.card K=2^m := (Nat.card_eq_fintype_card.symm.trans
    (GaloisField.card 2 m pos.ne'))
  obtain ⟨S,f,sz,rain⟩ := h
  have power : 2^m≤2^t := Nat.pow_le_pow_right (by decide) capacity
  have room : Fintype.card (Option K)≤S.card := by
    rw [Fintype.card_option,ksize]
    have : 0<2^t := by positivity
    omega
  obtain ⟨d,compat,allD⟩ := refine_colors (D:=Option K) S f
    (by simpa only [Fintype.card_fin,Fintype.card_option,ksize] using colors) room
  have hS := rainbow_spread cube_two rain compat allD
  let T := spread S d
  let B := Cube (2*(t+m))
  have order : Fintype.card (Cube (2*t) × (K×K))=Fintype.card B := by
    rw [Fintype.card_prod,Fintype.card_prod,cube_card,ksize,show Fintype.card B=2^(2*(t+m)) from cube_card _]
    rw [Nat.mul_add,pow_add,show 2*m=m+m by omega,pow_add]
  have two (z : Cube (2*t) × (K×K)) : z+z=0 :=
    Prod.ext (cube_two z.1) (Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _))
  obtain ⟨e⟩ := elementary_equiv two (cube_two (n:=2*(t+m))) order
  let g := splitColor f d ∘ e.symm
  let names : (Fin c ⊕ Option K) ≃ Fin (c+(2^m+1)) :=
    Fintype.equivOfCardEq (by simp [ksize])
  refine ⟨T.map e.toEmbedding,names ∘ g,?_,?_⟩
  · rw [card_map,show T.card=S.card*Fintype.card K from spread_size ..,ksize,←Nat.mul_assoc,sz,pow_add,Nat.mul_assoc]
  · intro z nz
    obtain ⟨a,ha,b,hb,ne,rep⟩ := transport_rainbow e hS z nz
    exact ⟨a,ha,b,hb,fun eq => ne (names.injective eq),rep⟩

end Green33BinaryDirections

#print axioms Green33BinaryDirections.initial
#print axioms Green33BinaryDirections.grow_budget
