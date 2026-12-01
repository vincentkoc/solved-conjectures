import Erdos722RectangularFiveBlockHistogram

/-! The complete distance distribution of the two-pencil embeddings
of a seventeen-point five-block design into every binary target of
degree divisible by four, including the 257-point design. -/
namespace Erdos722.EmbeddingAgreements
open OnePoint SublinePencils SublineEmbeddings
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable [CharP K 2] [CharP L 2]

theorem binary_five_block_distance_law {n : ℕ} (dv : 4∣n) (sk : Fintype.card K=16)
    (sl : Fintype.card L=2^n) :
    ∃ (E : Subfield K) (F : Subfield L),letI : Fintype E := Fintype.ofFinite E
                                        letI : Fintype F := Fintype.ofFinite F
                                        Nat.card E=4 ∧ Nat.card F=4 ∧
      (design E).IsBlockDesign 3 5 ∧ (design F).IsBlockDesign 3 5 ∧
      ∀ t s : OnePoint K,t≠s → Nonempty (accepted E E F F t s) ∧
        ∀ u : accepted E E F F t s,∀ j,neighbors E E F F u.val t s j=seventeenProfile (2^n-16) j := by
  obtain ⟨E,F,se,sf,de,df,all⟩ := five_block_embedding_family (dvd_trans (by decide : 2∣4) dv) sk sl
  let : Fintype E := Fintype.ofFinite E
  let : Fintype F := Fintype.ofFinite F
  have nz : n≠0 := by
    rintro rfl
    have := Fintype.one_lt_card (α:=L)
    rw [sl] at this
    contradiction
  have low : 16≤2^n := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dv)
  let x := 2^n-16
  have size : 2^n=x+16 := by dsimp only [x];omega
  refine ⟨E,F,se,sf,de,df,fun t s ts ↦ ?_⟩
  have num := (all t s ts).1
  rw [if_pos dv,size,show x+16-1=x+15 by omega] at num
  refine ⟨(Nat.card_pos_iff.mp (show 0<Nat.card (accepted E E F F t s) by rw [show Nat.card (accepted E E F F t s)=_ from num];positivity)).1,?_⟩
  exact fun u j ↦ seventeen_histogram E F sk se (sl.trans size) ts u.val u.prop num j

def profile257 (j : ℕ) : ℕ :=
  if j=0 then 62805632 else if j=1 then 4166955 else if j=2 then 133824
  else if j=3 then 1360 else if j=5 then 68 else if j=17 then 1 else 0

theorem seventeen_into_257_histogram (sk : Fintype.card K=16) (sl : Fintype.card L=256) :
    ∃ (E : Subfield K) (F : Subfield L),letI : Fintype E := Fintype.ofFinite E
                                        letI : Fintype F := Fintype.ofFinite F
                                        (design E).IsBlockDesign 3 5 ∧ (design F).IsBlockDesign 3 5 ∧
      ∀ t s : OnePoint K,t≠s → Nonempty (accepted E E F F t s) ∧
        ∀ u : accepted E E F F t s,∀ j,neighbors E E F F u.val t s j=profile257 j := by
  obtain ⟨E,F,_,_,de,df,all⟩ := binary_five_block_distance_law (n:=8) (by decide) sk sl
  refine ⟨E,F,de,df,fun t s ts ↦ ⟨(all t s ts).1,fun u j ↦ ?_⟩⟩
  rw [(all t s ts).2 u j]
  rfl

#print axioms binary_five_block_distance_law
#print axioms profile257
#print axioms seventeen_into_257_histogram
end Erdos722.EmbeddingAgreements
