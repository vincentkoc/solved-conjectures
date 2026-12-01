import Erdos722PrescribedPrimitiveCircles
import Erdos722QuadraticPencilAcceptance
import Erdos722PrimeExponentPunctures

/-! Realize both scalar fields. A prescribed pole and any one external
circle give a linear-size recognition test for this infinite family of
classical Steiner systems. -/
namespace Erdos722.ScalarGraphTests
open Finset OnePoint SublinePencils SublineEmbeddings TransversalGrids ErasedDirections OffPencil
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
variable [CharP K 2] [CharP L 2]

omit [DecidableEq K] in
theorem scalar_field_at_divisor {d n : ℕ} (pos : 0<d) (dv : d∣n) (order : Fintype.card K=2^n) :
    ∃ E : Subfield K,Nat.card E=2^d := by
  obtain ⟨f⟩ := TwoPunctures.embeds_at_divisor (K:=K) pos dv (by simpa only [Nat.card_eq_fintype_card] using order)
  exact ⟨f.fieldRange,(Nat.card_congr f.rangeRestrictFieldEquiv.toEquiv).symm.trans (GaloisField.card 2 d pos.ne')⟩

theorem binary_primitive_circle_family {d n : ℕ} (degree : 2≤d) (dv : d∣n)
    (sk : Fintype.card K=2^(2*d)) (sl : Fintype.card L=2^n) :
    let q := 2^d
    ∃ (E : Subfield K) (F : Subfield L),letI : Fintype E := Fintype.ofFinite E
                                        letI : Fintype F := Fintype.ofFinite F
      Nat.card E=q ∧ Nat.card F=q ∧ (design E).IsBlockDesign 3 (q+1) ∧ (design F).IsBlockDesign 3 (q+1) ∧
      (design E).card=q*(q^2+1) ∧ ∀ t : OnePoint K,
        ((design E).filter (fun A ↦ t∉A)).card=q^2*(q-1) ∧ ∃ U⊆poleBlocks E t,U.card=2*q+3 ∧
        ∀ A∈(design E).filter (fun B ↦ t∉B),(insert A U).card=2*q+4 ∧
          (∀ u : OnePoint K ↪ OnePoint L,(∀ B∈insert A U,B.map u∈design F) ↔ ∀ B∈design E,B.map u∈design F) ∧
          Nat.card {u : OnePoint K ↪ OnePoint L // ∀ B∈insert A U,B.map u∈design F}=
            (if 2*d∣n then (2^n+1)*2^n*(2^n-1)*(2*d) else 0) ∧
          Nat.card {u : Equiv.Perm (OnePoint K) // ∀ B∈insert A U,B.map u.toEmbedding∈design E}*(q^2-q)=
            2*Nat.card {u : Equiv.Perm (OnePoint K) // ∀ B∈U,B.map u.toEmbedding∈design E} := by
  let q := 2^d
  have pos : 0<d := by omega
  have large : 2<q := lt_of_lt_of_le (by decide : 2<2^2) (Nat.pow_le_pow_right (by decide) degree)
  have square : Fintype.card K=q^2 := by rw [sk,mul_comm,pow_mul]
  obtain ⟨E,se⟩ := scalar_field_at_divisor pos (dvd_mul_left d 2) sk
  obtain ⟨F,sf⟩ := scalar_field_at_divisor pos dv sl
  let : Fintype E := Fintype.ofFinite E
  let : Fintype F := Fintype.ofFinite F
  have ec : Fintype.card E=q := by simpa only [Nat.card_eq_fintype_card] using se
  have fc : Fintype.card F=q := by simpa only [Nat.card_eq_fintype_card] using sf
  have df := Sublines.blocks_isBlockDesign F.subtype (Equiv.refl (OnePoint L))
  rw [fc] at df
  have de := Sublines.blocks_isBlockDesign E.subtype (Equiv.refl (OnePoint K))
  rw [ec] at de
  have pts : Fintype.card (OnePoint K)=q^2+1 := Fintype.card_option.trans (congrArg (·+1) square)
  refine ⟨E,F,se,sf,de,df,(quadratic_design_counts (by omega : 2≤q) pts _ de ∞).1,?_⟩
  intro t
  obtain ⟨_,_,ext,U,sub,size,penc,_,all⟩ := prescribed_primitive_circles E q ec large square t
  refine ⟨ext,U,sub,size,?_⟩
  intro A hA
  obtain ⟨card,suc,tests⟩ := all A hA
  obtain ⟨iffF,countF⟩ := tests F
  have enum := countF sk sl
  simp only [show Nat.card F=q from sf,true_and] at enum
  refine ⟨card,iffF,enum,?_⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight suc),Nat.card_congr (Equiv.subtypeEquivRight penc)]
  exact quadratic_acceptance E ec large rfl square t

end Erdos722.ScalarGraphTests

#print axioms Erdos722.ScalarGraphTests.scalar_field_at_divisor
#print axioms Erdos722.ScalarGraphTests.binary_primitive_circle_family
