import Green33SmallGraphIsomorphisms
import Green33FiniteMooreOrders

/-! Up to ordinary graph isomorphism, precisely four abelian Cayley graphs
of positive even degree and diameter two have order at least the abelian
Moore bound minus one. -/
namespace Green33SmallCayley
open Finset Green33FiniteDefectOne Green33FiniteMoore Green33ReflectionRigidity
open scoped Pointwise Classical
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem top_graph_types (m : ℕ) (pos : 0 < m) (S : Finset G) (z : 0∉S) (ss : ∀ s∈S,-s∈S)
    (degree : (connectionGraph S z ss).IsRegularOfDegree (2*m))
    (diam : (connectionGraph S z ss).diam=2) (large : 2*m*(m+1)≤Fintype.card G) :
    (m=1 ∧ (Nonempty (connectionGraph S z ss ≃g fourGraph) ∨ Nonempty (connectionGraph S z ss ≃g fiveGraph))) ∨
    (m=2 ∧ (Nonempty (connectionGraph S z ss ≃g twelveGraph) ∨ Nonempty (connectionGraph S z ss ≃g thirteenGraph))) := by
  have size := ((connection_regular S z ss).degree_eq (0:G)).symm.trans (degree.degree_eq 0)
  have room : S.card+1<Fintype.card G := by
    rw [size]
    have sq : 1 ≤ m^2 := Nat.one_le_pow 2 m pos
    nlinarith only [large,sq]
  have full := (connection_diameter S z ss room).mp diam
  have budget := order_bound (insert 0 S) full
  rw [card_insert_of_notMem z,size] at budget
  have cap : Fintype.card G ≤ 2*m*(m+1)+1 := by nlinarith only [budget]
  have small : m < 3 := by
    by_contra! big
    have cut := directed_order_bound m big S size.le full
    omega
  have dimensions : m=1 ∨ m=2 := by omega
  rcases dimensions with rfl|rfl
  · refine Or.inl ⟨rfl,?_⟩
    have h : Valid S 2 := ⟨size,z,ss,full⟩
    have order : Fintype.card G=4 ∨ Fintype.card G=5 := by omega
    exact order.elim (fun eq=> Or.inl (four_type S h eq)) (fun eq=> Or.inr (five_type S h eq))
  refine Or.inr ⟨rfl,?_⟩
  have h : Valid S 4 := ⟨size,z,ss,full⟩
  have order : Fintype.card G=12 ∨ Fintype.card G=13 := by omega
  exact order.elim (fun eq=> Or.inl (twelve_type S h eq)) (fun eq=> Or.inr (thirteen_type S h eq))

private theorem order_of_model {H : SimpleGraph G} {n : ℕ} [NeZero n] {K : SimpleGraph (ZMod n)}
    (model : Nonempty (H ≃g K)) : Fintype.card G=n := by
  obtain ⟨e⟩ := model
  exact (Fintype.card_congr e.toEquiv).trans (ZMod.card n)

theorem defect_one_graph_types (m : ℕ) (pos : 0 < m) (S : Finset G) (z : 0∉S) (ss : ∀ s∈S,-s∈S)
    (degree : (connectionGraph S z ss).IsRegularOfDegree (2*m))
    (diam : (connectionGraph S z ss).diam=2) (order : Fintype.card G=2*m*(m+1)) :
    (m=1 ∧ Nonempty (connectionGraph S z ss ≃g fourGraph)) ∨
    (m=2 ∧ Nonempty (connectionGraph S z ss ≃g twelveGraph)) := by
  rcases top_graph_types m pos S z ss degree diam order.ge with ⟨rfl,a|b⟩|⟨rfl,c|d⟩
  · exact Or.inl ⟨rfl,a⟩
  · have other := order_of_model b;omega
  · exact Or.inr ⟨rfl,c⟩
  · have other := order_of_model d;omega

theorem moore_graph_types (m : ℕ) (pos : 0 < m) (S : Finset G) (z : 0∉S) (ss : ∀ s∈S,-s∈S)
    (degree : (connectionGraph S z ss).IsRegularOfDegree (2*m))
    (diam : (connectionGraph S z ss).diam=2) (order : Fintype.card G=2*m*(m+1)+1) :
    (m=1 ∧ Nonempty (connectionGraph S z ss ≃g fiveGraph)) ∨
    (m=2 ∧ Nonempty (connectionGraph S z ss ≃g thirteenGraph)) := by
  rcases top_graph_types m pos S z ss degree diam (by omega) with ⟨rfl,a|b⟩|⟨rfl,c|d⟩
  · have other := order_of_model a;omega
  · exact Or.inl ⟨rfl,b⟩
  · have other := order_of_model c;omega
  · exact Or.inr ⟨rfl,d⟩

private theorem graph_witness {n d:ℕ} [NeZero n] (S:Finset (ZMod n)) (h:Valid S d) (large:d+1<n) :
    (connectionGraph S h.2.1 h.2.2.1).IsRegularOfDegree d ∧
      (connectionGraph S h.2.1 h.2.2.1).diam=2 := by
  have room : S.card+1<Fintype.card (ZMod n) := by simpa only [h.1,ZMod.card] using large
  refine ⟨h.1 ▸ connection_regular S h.2.1 h.2.2.1,?_⟩
  exact (connection_diameter S h.2.1 h.2.2.1 room).mpr h.2.2.2

theorem four_graphs_attain :
    (fourGraph.IsRegularOfDegree 2 ∧ fourGraph.diam=2) ∧
    (fiveGraph.IsRegularOfDegree 2 ∧ fiveGraph.diam=2) ∧
    (twelveGraph.IsRegularOfDegree 4 ∧ twelveGraph.diam=2) ∧
    (thirteenGraph.IsRegularOfDegree 4 ∧ thirteenGraph.diam=2) := by
  exact ⟨graph_witness (d:=2) fourSet (by unfold Valid;decide +kernel) (by decide),
    graph_witness (d:=2) fiveSet (by unfold Valid;decide +kernel) (by decide),
    graph_witness (d:=4) twelveSet (by unfold Valid;decide +kernel) (by decide),
    graph_witness (d:=4) thirteenSet (by unfold Valid;decide +kernel) (by decide)⟩

#print axioms top_graph_types
#print axioms defect_one_graph_types
#print axioms moore_graph_types
#print axioms four_graphs_attain
end Green33SmallCayley
