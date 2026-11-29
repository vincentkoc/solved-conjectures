import Green33SquareOrderBinaryRank
import Green33SquareOrderPrimeQuotients

/-! The index of the doubling image decreases under quotients.
When that index is at most two, every order-four quotient is cyclic. -/
namespace Green33SquareOrder
noncomputable section
open Finset Green33EvenOrderDefect Green33TorsionDeficit
open scoped Classical
variable {G K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem quotient_torsion (φ:G→+K) (onto:Function.Surjective φ):
    (twoTorsion K).card≤(twoTorsion G).card:=by
  let f: G→+DoubleQuot K:=(projection K).comp φ
  have kills:(doubling G).range≤f.ker:=by
    rintro _ ⟨x,rfl⟩
    change projection K (φ (x+x))=0
    rw [map_add]
    exact (projection_zero _).mpr ⟨_,rfl⟩
  let g:=QuotientAddGroup.lift (doubling G).range f kills
  have sur:Function.Surjective g:=by
    intro z
    obtain ⟨a,rfl⟩:=QuotientAddGroup.mk'_surjective (doubling K).range z
    obtain ⟨x,rfl⟩:=onto a
    exact ⟨projection G x,rfl⟩
  simpa only [double_index] using Nat.card_le_card_of_surjective g sur

theorem onto_four (dv:4∣Fintype.card G) (small:(twoTorsion G).card≤2):
    ∃ φ:G→+ZMod 4,Function.Surjective φ:=by
  obtain ⟨S,card⟩:=quotient_of_size 4 G dv
  let Q:=G⧸S
  let _ : Fintype Q:=Fintype.ofFinite Q
  let π:G→+Q:=QuotientAddGroup.mk' S
  have sur:Function.Surjective π:=QuotientAddGroup.mk'_surjective S
  have c:IsAddCyclic Q:=cyclic_binary_group 2 (by rw [←Nat.card_eq_fintype_card]; exact card.trans (by decide)) ((quotient_torsion π sur).trans small)
  let e:Q ≃+ ZMod 4:=(zmodAddCyclicAddEquiv c).symm.trans (ZMod.ringEquivCongr card).toAddEquiv
  exact ⟨e.toAddMonoidHom.comp π,e.surjective.comp sur⟩

#print axioms quotient_torsion
#print axioms onto_four
end
end Green33SquareOrder
