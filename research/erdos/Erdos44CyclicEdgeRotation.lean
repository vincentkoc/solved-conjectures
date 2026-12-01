import FormalConjectures.ErdosProblems.«44»

/-! Rotate a cyclic Sidon set so that a prescribed edge region has at most
its average occupancy, then lift the residues to their usual representatives. -/

open Finset

namespace Erdos44CyclicEdgeRotation

def loadAt {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (D E : Finset G) (t : G) := (D.filter (fun x => x+t∈E)).card

theorem total_load {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (D E : Finset G) :
    ∑ t,loadAt D E t=D.card*E.card := by
  classical
  have fibre (x : G) : (∑ t : G,if x+t∈E then 1 else 0)=E.card := by
    calc
      _ = ∑ t : G,if t∈E then 1 else 0 := Equiv.sum_comp (Equiv.addLeft x)
        (fun t => if t∈E then (1:ℕ) else 0)
      _ = _ := by simp
  simp only [loadAt,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  simp_rw [fibre]
  simp

theorem small_rotation {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (D E : Finset G) :
    ∃ t : G, Fintype.card G*loadAt D E t ≤ D.card*E.card := by
  by_contra! h
  have lt := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun t _ => h t)
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum,total_load] at lt
  exact (lt_irrefl _ lt)

def representatives {Q : ℕ} (D : Finset (ZMod Q)) (t : ZMod Q) : Finset ℕ :=
  D.image (fun x => (x+t).val)

theorem card_representatives {Q : ℕ} [NeZero Q] (D : Finset (ZMod Q)) (t : ZMod Q) :
    (representatives D t).card=D.card := by
  exact card_image_of_injective _ ((ZMod.val_injective Q).comp (add_left_injective t))

theorem representatives_sidon {Q : ℕ} [NeZero Q] {D : Finset (ZMod Q)} (t : ZMod Q)
    (sid : IsSidon (D:Set (ZMod Q))) : IsSidon (representatives D t : Set ℕ) := by
  intro a ha b hb c hc d hd eq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hd
  have e := congrArg (fun v : ℕ => (v : ZMod Q)) eq
  push_cast at e
  simp only [ZMod.natCast_zmod_val] at e
  have e' : i+k=j+l := by linear_combination e
  rcases sid i hi j hj k hk l hl e' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

def edge (Q W : ℕ) : Finset ℕ := range W ∪ Ico (Q-W) Q

theorem card_edge (Q W : ℕ) : (edge Q W).card ≤ 2*W := by
  have h := card_union_le (range W) (Ico (Q-W) Q)
  simp only [card_range,Nat.card_Ico] at h
  unfold edge
  omega

theorem rotated_window {Q : ℕ} [NeZero Q] (D : Finset (ZMod Q)) (sid : IsSidon (D:Set (ZMod Q)))
    (W : ℕ) : ∃ S : Finset ℕ, S⊆range Q ∧ IsSidon (S:Set ℕ) ∧ S.card=D.card ∧
      Q*(S∩edge Q W).card ≤ D.card*(2*W) := by
  let E := (univ : Finset (ZMod Q)).filter (fun x => x.val∈edge Q W)
  have size : E.card≤(edge Q W).card := card_le_card_of_injOn ZMod.val
    (fun x hx => (mem_filter.mp hx).2) (ZMod.val_injective Q).injOn
  obtain ⟨t,ht⟩ := small_rotation D E
  refine ⟨representatives D t,?_,representatives_sidon t sid,card_representatives D t,?_⟩
  · intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (ZMod.val_lt _)
  · have eq : (representatives D t∩edge Q W)=
        (D.filter (fun x => x+t∈E)).image (fun x => (x+t).val) := by
      ext z
      simp only [representatives,mem_inter,mem_image,mem_filter,E,mem_univ,true_and]
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,he⟩
        exact ⟨x,⟨hx,he⟩,rfl⟩
      · rintro ⟨x,⟨hx,he⟩,rfl⟩
        exact ⟨⟨x,hx,rfl⟩,he⟩
    have inject : Function.Injective (fun x : ZMod Q => (x+t).val) := (ZMod.val_injective Q).comp (add_left_injective t)
    rw [eq,card_image_of_injective _ inject]
    rw [ZMod.card] at ht
    exact ht.trans (Nat.mul_le_mul_left _ (size.trans (card_edge Q W)))

end Erdos44CyclicEdgeRotation
