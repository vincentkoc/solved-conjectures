import Erdos722EmbeddingSpectrum
import Erdos722EmbeddingImageDesign
import Erdos722PrimeExponentPunctures

/-! Two pencils in the 17-point Steiner five-block system recognize its
embeddings into every binary even-degree target with five-point sublines. -/
namespace Erdos722.SublineEmbeddings
open OnePoint SublinePencils TwoPunctures
variable {K L : Type*} [Field K] [Field L]
variable [DecidableEq K] [Fintype K] [DecidableEq L] [Fintype L] [CharP K 2] [CharP L 2]

omit [DecidableEq L] in
theorem four_subfield {n : ℕ} (even : 2∣n) (sl : Fintype.card L=2^n) :
    ∃ F : Subfield L,Nat.card F=4 := by
  have size : Nat.card L=2^n := by rwa [Nat.card_eq_fintype_card]
  obtain ⟨h⟩ := embeds_at_divisor (e:=2) (by decide) even size
  exact ⟨h.fieldRange,(Nat.card_congr h.rangeRestrictFieldEquiv.toEquiv).symm.trans (GaloisField.card 2 2 (by decide))⟩

theorem five_block_embedding_family {n : ℕ} (even : 2∣n) (sk : Fintype.card K=16)
    (sl : Fintype.card L=2^n) :
    ∃ (E : Subfield K) (F : Subfield L),letI : Fintype E := Fintype.ofFinite E
                                        letI : Fintype F := Fintype.ofFinite F
                                        Nat.card E=4 ∧ Nat.card F=4 ∧
      (design E).IsBlockDesign 3 5 ∧ (design F).IsBlockDesign 3 5 ∧
      ∀ t s : OnePoint K,t≠s →
        Nat.card {u : OnePoint K ↪ OnePoint L // mapsPencil E F u t ∧ mapsPencil E F u s}=
          (if 4∣n then (2^n+1)*2^n*(2^n-1)*4 else 0) ∧
        (4∣n → (acceptedImages E E F F t s).IsBlockDesign 3 17 ∧
          (acceptedImages E E F F t s).card*680=(2^n+1).choose 3) := by
  obtain ⟨E,he⟩ := four_subfield (L:=K) (n:=4) (by decide) sk
  obtain ⟨F,hf⟩ := four_subfield even sl
  let : Fintype E := Fintype.ofFinite E
  let : Fintype F := Fintype.ofFinite F
  have e4 : Fintype.card E=4 := by simpa only [Nat.card_eq_fintype_card] using he
  have f4 : Fintype.card F=4 := by simpa only [Nat.card_eq_fintype_card] using hf
  have ep : E≠⊤ := by
    intro h
    have eq : Nat.card E=Nat.card K := h ▸ Nat.card_congr (Subfield.topEquiv (K:=K)).toEquiv
    rw [Nat.card_eq_fintype_card (α:=K),sk] at eq
    omega
  have ec : 2<Fintype.card E := by omega
  have eD := Sublines.blocks_isBlockDesign E.subtype (Equiv.refl (OnePoint K))
  have fD := Sublines.blocks_isBlockDesign F.subtype (Equiv.refl (OnePoint L))
  rw [e4] at eD
  rw [f4] at fD
  refine ⟨E,F,he,hf,eD,fD,fun t s ts ↦ ⟨?_,?_⟩⟩
  · simpa only [he,hf,true_and] using embedding_spectrum E E F F ep ep ec ec 2 2 (d:=4) sk sl ts
  · intro dv
    have num := prime_degree_hom_count (K:=K) (L:=L) 2 2 (d:=4) sk sl
    rw [if_pos ⟨rfl,dv⟩] at num
    have em : Nonempty (K →+* L) := by
      by_contra! h
      rw [Nat.card_of_isEmpty] at num
      contradiction
    obtain ⟨f⟩ := em
    simpa only [sk,sl,show (16+1).choose 3=680 by decide] using image_design_and_count E E F F ep ep ec ec (he.trans hf.symm) (he.trans hf.symm) f ts

#print axioms four_subfield
#print axioms five_block_embedding_family
end Erdos722.SublineEmbeddings
