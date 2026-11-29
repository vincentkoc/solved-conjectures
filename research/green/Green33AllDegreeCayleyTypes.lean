import Green33TopCayleyGraphTypes
import Green33AbelianOddDegreeGap

/-! The odd-degree Moore bound leaves one additional graph, the eight-cycle
with opposite vertices joined. Together the two parities give five types. -/
namespace Green33SmallCayley
open Finset Green33FiniteDefectOne Green33ReflectionRigidity Green33SquareOrder
open scoped Classical Pointwise
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def eightSet : Finset (ZMod 8) := {1,4,7}
def eightGraph := connectionGraph eightSet (by decide) (by decide)

private theorem eight_table : ∀ S : Finset (ZMod 8), Valid S 3 →
    ∃ a : ZMod 8, Code (fun x => a*x) S eightSet := by
  unfold Valid Code
  decide +kernel

theorem eight_type (S : Finset G) (h : Valid S 3) (order : Fintype.card G=8) :
    Nonempty (connectionGraph S h.2.1 h.2.2.1 ≃g eightGraph) := by
  let D := insert 0 S
  have count : D.card=2*2 := by simp [D,card_insert_of_notMem h.2.1,h.1]
  have stable : reflectedPart D 0=D := by
    apply filter_eq_self.mpr
    intro x hx
    rw [zero_sub]
    rcases mem_insert.mp hx with rfl|hx
    · simp [D]
    exact mem_insert_of_mem (h.2.2.1 x hx)
  obtain ⟨_,_,torsion,_⟩ := fold_at_square 2 order D count 0 stable h.2.2.2
  have cyclic := cyclic_binary_group 3 order torsion.le
  let e := (zmodAddCyclicAddEquiv cyclic).symm.trans
    (ZMod.ringEquivCongr (Nat.card_eq_fintype_card.trans order)).toAddEquiv
  obtain ⟨_,code⟩ := eight_table _ (valid_map e S 3 h)
  exact graph_iso_of_code S eightSet _ _ _ _ (order.trans (ZMod.card 8).symm) _
    (code_transport e S eightSet code)

private theorem room_of_diameter (S : Finset G) (z : 0∉S) (ss : ∀ x∈S,-x∈S)
    (diam : (connectionGraph S z ss).diam=2) : S.card+1<Fintype.card G := by
  let C := connectionGraph S z ss
  have two : C.ediam=2 := (ENat.toNat_eq_iff (by decide : (2:ℕ)≠0)).mp diam
  by_contra! small
  have all : insert 0 S=univ := eq_univ_of_card _ (le_antisymm (card_le_univ _) (by
    rw [card_insert_of_notMem z];exact small))
  have step : C.ediam≤1 := by
    apply SimpleGraph.ediam_le_of_edist_le
    intro x y
    have inc : y-x ∈ insert 0 S := all ▸ mem_univ _
    rcases mem_insert.mp inc with eq|edge
    · exact SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inr (sub_eq_zero.mp eq).symm)
    exact SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl (show C.Adj x y from edge))
  rw [two] at step
  exact (by decide : ¬(2:ℕ∞)≤1) step

omit [AddCommGroup G] [DecidableEq G] in
private theorem even_order_of_odd_degree {C : SimpleGraph G} (d : ℕ)
    (regular : C.IsRegularOfDegree d) (odd : Odd d) : Even (Fintype.card G) := by
  classical
  simpa [regular.degree_eq,odd] using C.even_card_odd_degree_vertices

/-- At the largest two orders allowed by the abelian degree-diameter bound
there are exactly five undirected graph isomorphism types across all degrees. -/
theorem all_degree_graph_types (d : ℕ) (S : Finset G) (z : 0∉S) (ss : ∀ s∈S,-s∈S)
    (degree : (connectionGraph S z ss).IsRegularOfDegree d)
    (diam : (connectionGraph S z ss).diam=2) (large : d*(d+2)≤2*Fintype.card G+1) :
    (d=2 ∧ (Nonempty (connectionGraph S z ss ≃g fourGraph) ∨ Nonempty (connectionGraph S z ss ≃g fiveGraph))) ∨
    (d=3 ∧ Nonempty (connectionGraph S z ss ≃g eightGraph)) ∨
    (d=4 ∧ (Nonempty (connectionGraph S z ss ≃g twelveGraph) ∨ Nonempty (connectionGraph S z ss ≃g thirteenGraph))) := by
  have size := ((connection_regular S z ss).degree_eq (0:G)).symm.trans (degree.degree_eq 0)
  have room := room_of_diameter S z ss diam
  have full := (connection_diameter S z ss room).mp diam
  have upper := order_bound (insert 0 S) full
  rw [card_insert_of_notMem z,size] at upper
  obtain ⟨m,rfl|rfl⟩ : ∃ m, d=2*m ∨ d=2*m+1 := ⟨d/2,by omega⟩
  · have pos : 0 < m := by
      by_contra! hz
      have hm : m=0 := by omega
      subst m
      norm_num at upper size
      omega
    have lb : 2*m*(m+1)≤Fintype.card G := by
      have eq : 2*m*(2*m+2)=2*(2*m*(m+1)) := by ring
      omega
    rcases top_graph_types m pos S z ss degree diam lb with ⟨rfl,types⟩|⟨rfl,types⟩
    · exact Or.inl ⟨rfl,types⟩
    exact Or.inr (Or.inr ⟨rfl,types⟩)
  have parity := even_order_of_odd_degree _ degree (show Odd (2*m+1) from ⟨m,rfl⟩)
  obtain ⟨c,hc⟩ := parity
  have small : m < 2 := by
    by_contra! big
    have bound := undirected_odd_degree (m+1) (by omega) S z ss (by omega) full
    nlinarith only [large,bound]
  have mone : m=1 := by
    by_contra hn
    have hm : m=0 := by omega
    subst m
    norm_num at upper size
    omega
  subst m
  norm_num at upper large size
  have eight : Fintype.card G=8 := by omega
  exact Or.inr (Or.inl ⟨rfl,eight_type S ⟨size,z,ss,full⟩ eight⟩)

theorem eight_graph_attains : eightGraph.IsRegularOfDegree 3 ∧ eightGraph.diam=2 := by
  have h : Valid eightSet 3 := by unfold Valid; decide +kernel
  have room : eightSet.card+1<Fintype.card (ZMod 8) := by decide
  exact ⟨h.1 ▸ connection_regular eightSet _ _,(connection_diameter eightSet _ _ room).mpr h.2.2.2⟩

#print axioms eight_type
#print axioms all_degree_graph_types
#print axioms eight_graph_attains
end Green33SmallCayley
