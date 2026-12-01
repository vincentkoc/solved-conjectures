import Erdos722BinaryFiveBlockEmbeddings

/-! The 257-point target contains exactly 4,112 possible 17-point
images. The larger-than-source 65-point target admits no such embedding. -/
namespace Erdos722.SublineEmbeddings
open OnePoint SublinePencils
variable {K L : Type*} [Field K] [Field L]
variable [DecidableEq K] [Fintype K] [DecidableEq L] [Fintype L] [CharP K 2] [CharP L 2]

theorem seventeen_into_257 (sk : Fintype.card K=16) (sl : Fintype.card L=256) :
    ∃ (E : Subfield K) (F : Subfield L),letI : Fintype E := Fintype.ofFinite E
                                        letI : Fintype F := Fintype.ofFinite F
                                        (design E).IsBlockDesign 3 5 ∧ (design F).IsBlockDesign 3 5 ∧
      ∀ t s : OnePoint K,t≠s →
        Nat.card {u : OnePoint K ↪ OnePoint L // mapsPencil E F u t ∧ mapsPencil E F u s}=67107840 ∧
        (acceptedImages E E F F t s).IsBlockDesign 3 17 ∧ (acceptedImages E E F F t s).card=4112 := by
  obtain ⟨E,F,_,_,ed,fd,h⟩ := five_block_embedding_family (n:=8) (by decide) sk sl
  let : Fintype E := Fintype.ofFinite E
  let : Fintype F := Fintype.ofFinite F
  refine ⟨E,F,ed,fd,fun t s ts ↦ ?_⟩
  obtain ⟨cnt,h'⟩ := h t s ts
  obtain ⟨des,card⟩ := h' (by decide)
  have fact := Nat.descFactorial_eq_factorial_mul_choose (2^8+1) 3
  rw [show Nat.descFactorial (2^8+1) 3=16776960 by decide,show Nat.factorial 3=6 by decide] at fact
  exact ⟨cnt,des,by omega⟩

theorem seventeen_into_65 (sk : Fintype.card K=16) (sl : Fintype.card L=64) :
    ∃ (E : Subfield K) (F : Subfield L),letI : Fintype E := Fintype.ofFinite E
                                        letI : Fintype F := Fintype.ofFinite F
                                        (design E).IsBlockDesign 3 5 ∧ (design F).IsBlockDesign 3 5 ∧
      ∀ t s : OnePoint K,t≠s → ∀ u : OnePoint K ↪ OnePoint L,¬(mapsPencil E F u t ∧ mapsPencil E F u s) := by
  obtain ⟨E,F,_,_,ed,fd,h⟩ := five_block_embedding_family (n:=6) (by decide) sk sl
  let : Fintype E := Fintype.ofFinite E
  let : Fintype F := Fintype.ofFinite F
  refine ⟨E,F,ed,fd,fun t s ts u hu ↦ ?_⟩
  have zero : Nat.card {u : OnePoint K ↪ OnePoint L // mapsPencil E F u t ∧ mapsPencil E F u s}=0 := (h t s ts).1
  let x : {u : OnePoint K ↪ OnePoint L // mapsPencil E F u t ∧ mapsPencil E F u s} := ⟨u,hu⟩
  have : Nonempty {u : OnePoint K ↪ OnePoint L // mapsPencil E F u t ∧ mapsPencil E F u s} := ⟨x⟩
  have pos := Nat.card_pos (α:={u : OnePoint K ↪ OnePoint L // mapsPencil E F u t ∧ mapsPencil E F u s})
  omega

#print axioms seventeen_into_257
#print axioms seventeen_into_65
end Erdos722.SublineEmbeddings
