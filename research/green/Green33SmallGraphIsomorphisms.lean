import Green33SmallAbelianModels
import Green33SmallConnectionTables
import Green33DefectOneGraphDiameter

/-! Classification up to abstract graph isomorphism at orders four, five,
twelve, and thirteen. The isomorphisms also cover noncyclic presentations. -/
namespace Green33SmallCayley
open Finset Green33FiniteDefectOne
open scoped Pointwise
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def fourGraph := connectionGraph fourSet (by decide) (by decide)
def fiveGraph := connectionGraph fiveSet (by decide) (by decide)
def twelveGraph := connectionGraph twelveSet (by decide) (by decide)
def thirteenGraph := connectionGraph thirteenSet (by decide) (by decide)

omit [DecidableEq G] in
theorem graph_iso_of_code {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (S : Finset G) (T : Finset H) (sz : 0∉S) (ss : ∀ x∈S,-x∈S)
    (tz : 0∉T) (ts : ∀ x∈T,-x∈T) (card : Fintype.card G=Fintype.card H)
    (f : G→H) (code : Code f S T) :
    Nonempty (connectionGraph S sz ss ≃g connectionGraph T tz ts) := by
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun x y=>code.1 x y,card⟩)
  exact ⟨{toEquiv:=e,map_rel_iff':=fun {x y}=> (code.2 x y).symm}⟩

theorem four_type (S : Finset G) (h : Valid S 2) (order : Fintype.card G=4) :
    Nonempty (connectionGraph S h.2.1 h.2.2.1 ≃g fourGraph) := by
  have ord := Nat.card_eq_fintype_card.trans order
  suffices code : ∃ f:G→ZMod 4,Code f S fourSet by
    obtain ⟨f,hf⟩ := code
    exact graph_iso_of_code S fourSet _ _ _ _ (order.trans (ZMod.card 4).symm) f hf
  rcases four_models ord with cyclic|klein
  · obtain ⟨e⟩ := cyclic
    exact ⟨_,code_transport e S fourSet (cyclic_four _ (valid_map e S 2 h))⟩
  obtain ⟨e⟩ := klein
  obtain ⟨_,hm⟩ := klein_four _ (valid_map e S 2 h)
  exact ⟨_,code_transport e S fourSet hm⟩

theorem five_type (S : Finset G) (h : Valid S 2) (order : Fintype.card G=5) :
    Nonempty (connectionGraph S h.2.1 h.2.2.1 ≃g fiveGraph) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨e⟩ := prime_model (G:=G) 5 (Nat.card_eq_fintype_card.trans order)
  obtain ⟨_,code⟩ := cyclic_five _ (valid_map e S 2 h)
  exact graph_iso_of_code S fiveSet _ _ _ _ (order.trans (ZMod.card 5).symm) _
    (code_transport e S fiveSet code)

theorem twelve_type (S : Finset G) (h : Valid S 4) (order : Fintype.card G=12) :
    Nonempty (connectionGraph S h.2.1 h.2.2.1 ≃g twelveGraph) := by
  suffices code : ∃ f:G→ZMod 12,Code f S twelveSet by
    obtain ⟨f,hf⟩ := code
    exact graph_iso_of_code S twelveSet _ _ _ _ (order.trans (ZMod.card 12).symm) f hf
  rcases twelve_models order with cyclic|klein
  · obtain ⟨e⟩ := cyclic
    have eq := cyclic_twelve _ (valid_map e S 4 h)
    have c : Code id (S.map e.toEquiv.toEmbedding) twelveSet := by
      rw [eq];exact ⟨fun _ _ h=>h,fun _ _=>Iff.rfl⟩
    exact ⟨_,code_transport e S twelveSet c⟩
  obtain ⟨e⟩ := klein
  obtain ⟨_,c⟩ := noncyclic_twelve _ (valid_map e S 4 h)
  exact ⟨_,code_transport e S twelveSet c⟩

theorem thirteen_type (S : Finset G) (h : Valid S 4) (order : Fintype.card G=13) :
    Nonempty (connectionGraph S h.2.1 h.2.2.1 ≃g thirteenGraph) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨e⟩ := prime_model (G:=G) 13 (Nat.card_eq_fintype_card.trans order)
  obtain ⟨_,c⟩ := cyclic_thirteen _ (valid_map e S 4 h)
  exact graph_iso_of_code S thirteenSet _ _ _ _ (order.trans (ZMod.card 13).symm) _
    (code_transport e S thirteenSet c)

#print axioms graph_iso_of_code
#print axioms four_type
#print axioms five_type
#print axioms twelve_type
#print axioms thirteen_type
end Green33SmallCayley
