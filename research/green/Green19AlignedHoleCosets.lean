import Green19TripartiteHoleClosure

/-! Every nonempty closed component of the missing cells has aligned subgroup cosets
as its row, column and sum classes. -/

open Green19TripartiteHoleClosure

namespace Green19AlignedHoleCosets

variable {G : Type*} [AddCommGroup G] {B : G → G → Prop}

def subgroup (h : Closed B) {a b : G} (hab : B a b) : AddSubgroup G :=
  AddSubgroup.ofSub {t | B a (b+t)} ⟨0,by simpa using hab⟩ (by
    intro u hu t ht
    simpa only [Set.mem_ofPred_eq,sub_eq_add_neg] using (row_translation h hab ht u).1 hu)

theorem row_iff (h : Closed B) {a b : G} (hab : B a b) (y : G) :
    B a y ↔ y-b∈subgroup h hab := by
  change B a y ↔ B a (b+(y-b))
  rw [add_sub_cancel]

theorem col_iff (h : Closed B) {a b : G} (hab : B a b) (x : G) :
    B x b ↔ x-a∈subgroup h hab := by
  change B x b ↔ B a (b+(x-a))
  rw [aligned h hab,add_sub_cancel]

theorem sum_iff (h : Closed B) {a b : G} (hab : B a b) (z : G) :
    rowEdge B a z ↔ z-(a+b)∈subgroup h hab := by
  change B a (z-a) ↔ B a (b+(z-(a+b)))
  rw [show b+(z-(a+b))=z-a by abel]

theorem rows_of_coset (h : Closed B) {a b : G} (hab : B a b) {x : G}
    (hx : x-a∈subgroup h hab) (y : G) : B x y ↔ y-b∈subgroup h hab :=
  (same_row h hab ((col_iff h hab x).2 hx) y).symm.trans (row_iff h hab y)

theorem columns_of_coset (h : Closed B) {a b : G} (hab : B a b) {y : G}
    (hy : y-b∈subgroup h hab) (x : G) : B x y ↔ x-a∈subgroup h hab :=
  (same_col h hab ((row_iff h hab y).2 hy) x).symm.trans (col_iff h hab x)

theorem symbols_of_coset (h : Closed B) {a b : G} (hab : B a b) {z : G}
    (hz : z-(a+b)∈subgroup h hab) (x : G) : rowEdge B x z ↔ x-a∈subgroup h hab := by
  have c := (common_symbol h hab z).1 ((sum_iff h hab z).2 hz)
  exact ((show rowEdge B x z ↔ B x b from
    ⟨fun r => (h x b z).2.2 r c,fun hb => (h x b z).2.1 hb c⟩)).trans (col_iff h hab x)

end Green19AlignedHoleCosets
