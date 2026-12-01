import Green51LineScalarEvents

/-! # Two kinds of obstruction to an allowed sum on a translated line -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51SharedLines

variable {Q K : Type*} [AddCommGroup Q] [DecidableEq Q] [Field K] [DecidableEq K]

def rowBank (Y : Finset Q) (A B : Finset K) (s : K) (t : Q → K) : Finset (Q × K) :=
  A.image (fun a => (0,s*a)) ∪ Y.biUnion (fun j => B.image (fun b => (j,t j+s*b)))

theorem mem_bank {Y : Finset Q} {A B : Finset K} {s : K} {t : Q → K} {j : Q} {x : K} :
    (j,x) ∈ rowBank Y A B s t ↔
      (j=0 ∧ ∃ a ∈ A,s*a=x) ∨ (j ∈ Y ∧ ∃ b ∈ B,t j+s*b=x) := by
  classical
  constructor
  · rintro h
    rcases mem_union.mp h with h|h
    · obtain ⟨a,ha,eq⟩ := mem_image.mp h
      exact Or.inl ⟨(congrArg Prod.fst eq).symm,a,ha,congrArg Prod.snd eq⟩
    · obtain ⟨i,hi,v⟩ := mem_biUnion.mp h
      obtain ⟨b,hb,eq⟩ := mem_image.mp v
      have same : i=j := congrArg Prod.fst eq
      subst i
      exact Or.inr ⟨hi,b,hb,congrArg Prod.snd eq⟩
  · rintro (⟨rfl,a,ha,rfl⟩|⟨hj,b,hb,rfl⟩)
    · exact mem_union_left _ (mem_image_of_mem _ ha)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_image_of_mem _ hb⟩)

theorem bank_card (Y : Finset Q) (A B : Finset K) (s : K) (t : Q → K) :
    (rowBank Y A B s t).card ≤ A.card+Y.card*B.card := by
  classical
  refine (card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)
  calc _ ≤ ∑ j ∈ Y,(B.image fun b => (j,t j+s*b)).card := card_biUnion_le
       _ ≤ ∑ _j ∈ Y,B.card := sum_le_sum fun i _ => card_image_le
       _ = _ := by simp

def offsets (B : Finset K) (s x : K) : Finset K := B.image fun b => x-s*b

theorem is_offset {B : Finset K} {s t x : K} :
    (∃ b ∈ B,t+s*b=x) ↔ t ∈ offsets B s x := by
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact mem_image.mpr ⟨b,hb,by simp⟩
  · rintro h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact ⟨b,hb,by simp⟩

variable [CharP K 2]

theorem shared_hit {Y : Finset Q} {A B : Finset K} {s : K} {t : Q → K}
    {h j : Q} (hn : h≠0) {x d z v : K} (pair : x+v=z)
    (vb : ∃ b ∈ B,t j+s*b=v) (hit : (h,x+d) ∈ rowBank Y A B s t) :
    (j=h ∧ ∃ b ∈ B-B,s*b=z+d) ∨ (j≠h ∧ t h ∈ offsets B s (x+d)) := by
  rcases mem_bank.mp hit with ⟨zero,_⟩|⟨_,privateHit⟩
  · exact False.elim (hn zero)
  by_cases eq : j=h
  · subst h
    obtain ⟨a,ha,va⟩ := vb
    obtain ⟨b,hb,xb⟩ := privateHit
    refine Or.inl ⟨rfl,b-a,sub_mem_sub hb ha,?_⟩
    rw [mul_sub]
    have neg : -v=v := neg_eq_of_add_eq_zero_right (CharTwo.add_self_eq_zero v)
    calc s*b-s*a = (t j+s*b)-(t j+s*a) := by abel
         _ = (x+d)-v := by rw [va,xb]
         _ = z+d := by rw [sub_eq_add_neg,neg,←pair];abel
  · exact Or.inr ⟨eq,is_offset.mp privateHit⟩

theorem private_hit {Y : Finset Q} {A B : Finset K} {s : K} {t : Q → K}
    (two : ∀ a : Q,a+a=0) {h j : Q} {x d z v : K} (pair : x+v=z)
    (xa : ∃ a ∈ A,s*a=x) (hit : (j+h,v+d) ∈ rowBank Y A B s t) :
    (j=h ∧ ∃ a ∈ A-A,s*a=z+d) ∨ t (j+h) ∈ offsets B s (v+d) := by
  rcases mem_bank.mp hit with ⟨jh,b,hb,xb⟩|⟨_,p⟩
  · obtain ⟨a,ha,xx⟩ := xa
    have eq : j=h := add_right_cancel (jh.trans (two h).symm)
    refine Or.inl ⟨eq,b-a,sub_mem_sub hb ha,?_⟩
    rw [mul_sub,xx,xb,sub_eq_add_neg,neg_eq_of_add_eq_zero_right (CharTwo.add_self_eq_zero x),←pair]
    abel
  · exact Or.inr (is_offset.mp p)

end Green51SharedLines

#print axioms Green51SharedLines.mem_bank
#print axioms Green51SharedLines.bank_card
#print axioms Green51SharedLines.is_offset
#print axioms Green51SharedLines.shared_hit
#print axioms Green51SharedLines.private_hit
