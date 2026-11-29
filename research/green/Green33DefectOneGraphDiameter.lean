import Green33DefectOneCayleyWitnesses
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! The additive coverage predicate in the defect-one classification is
equivalent to the degree and diameter conditions on the Cayley graph. -/
namespace Green33FiniteDefectOne
open Finset
open scoped Pointwise Classical
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The simple Cayley graph of an inverse-closed connection set. -/
def connectionGraph (S : Finset G) (hz : 0 ∉ S) (hs : ∀ s ∈ S, -s ∈ S) : SimpleGraph G where
  Adj u v := v - u ∈ S
  symm := ⟨fun u v h => by simpa only [neg_sub] using hs (v - u) h⟩
  loopless := ⟨fun u h => hz (by simpa only [sub_self] using h)⟩

variable (S : Finset G) (hz : 0 ∉ S) (hs : ∀ s ∈ S, -s ∈ S)

omit [DecidableEq G] in
theorem connection_regular : (connectionGraph S hz hs).IsRegularOfDegree S.card := by
  intro u
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_coe]
  apply Fintype.card_congr
  exact { toFun := fun v => ⟨v.val - u, v.property⟩
          invFun := fun s => ⟨s.val + u, by change s.val + u-u ∈ S; simp [s.property]⟩
          left_inv := by intro v; ext; simp
          right_inv := by intro s; ext; simp }

omit [Fintype G] in
private theorem one_step (u v : G) :
    (connectionGraph S hz hs).edist u v ≤ 1 ↔ v - u ∈ insert 0 S := by
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq, mem_insert]
  change (v - u ∈ S ∨ u = v) ↔ v - u = 0 ∨ v - u ∈ S
  rw [sub_eq_zero]
  tauto

theorem connection_two_steps :
    (connectionGraph S hz hs).ediam ≤ 2 ↔ insert 0 S + insert 0 S = univ := by
  let C := connectionGraph S hz hs
  constructor
  · intro diam
    apply eq_univ_of_forall
    intro x
    by_cases short : C.edist 0 x ≤ 1
    · have hx := (one_step S hz hs 0 x).mp short
      exact mem_add.mpr ⟨0,mem_insert_self ..,x,by simpa using hx,zero_add x⟩
    have neq : (0 : G) ≠ x := by rintro rfl; simp [C] at short
    have noedge : ¬C.Adj 0 x := fun h => short (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl h))
    have meet : (C.commonNeighbors 0 x).Nonempty := Set.nonempty_iff_ne_empty.mpr (fun h =>
      (not_lt_of_ge (C.edist_le_ediam.trans diam)) (C.two_lt_edist_iff.mpr ⟨neq,noedge,h⟩))
    obtain ⟨y,hy⟩ := meet
    obtain ⟨left, right⟩ := C.mem_commonNeighbors.mp hy
    have a : y - 0 ∈ S := left
    have b : x - y ∈ S := right.symm
    exact mem_add.mpr ⟨y,mem_insert_of_mem (by simpa using a),x - y,mem_insert_of_mem b,by abel⟩
  · intro full
    apply SimpleGraph.ediam_le_of_edist_le
    intro u v
    obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp (full ▸ mem_univ (v - u))
    have s := (one_step S hz hs u (u + a)).mpr (by simpa using ha)
    have diff : v - (u + a) = b := by
      rw [show v - (u + a) = v - u - a by abel, ← eq]
      abel
    have t := (one_step S hz hs (u + a) v).mpr (diff ▸ hb)
    exact C.edist_triangle.trans ((add_le_add s t).trans_eq (by rfl))

theorem connection_diameter (size : S.card + 1 < Fintype.card G) :
    (connectionGraph S hz hs).diam = 2 ↔ insert 0 S + insert 0 S = univ := by
  let C := connectionGraph S hz hs
  have normalize : C.diam = 2 ↔ C.ediam = 2 := by
    change C.ediam.toNat = 2 ↔ C.ediam = 2
    exact ENat.toNat_eq_iff (by decide)
  rw [normalize, ← connection_two_steps S hz hs]
  refine ⟨fun h => h.le, fun h => le_antisymm h ?_⟩
  have small : (insert 0 S).card < (univ : Finset G).card := by
    simpa [card_insert_of_notMem hz] using size
  obtain ⟨x,_,outside⟩ := exists_mem_notMem_of_card_lt_card small
  have gap : 1 < C.edist 0 x := lt_of_not_ge (fun h => outside (by simpa using (one_step S hz hs 0 x).mp h))
  exact (Order.add_one_le_of_lt gap).trans C.edist_le_ediam

/-- The existence classification with mathlib's graph degree and
ordinary diameter. The order and the group range agree with He and Zhou. -/
theorem simple_graph_classification (m : ℕ) (pos : 0 < m) :
    (∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G),
      Fintype.card G = 2 * m * (m + 1) ∧ ∃ (S : Finset G) (hz : 0 ∉ S) (hs : ∀ s ∈ S, -s ∈ S),
      (connectionGraph S hz hs).IsRegularOfDegree (2 * m) ∧
      (connectionGraph S hz hs).diam = 2) ↔ m = 1 ∨ m = 2 := by
  rw [← defect_one_classification m pos]
  have order : 2 * m + 1 < 2 * m * (m + 1) := by nlinarith [Nat.one_le_pow 2 m pos]
  constructor
  · rintro ⟨G,grp,fin,deq,ord,S,hz,hs,regular,diam⟩
    have degree := (connection_regular S hz hs).degree_eq (0 : G)
    have k := degree.symm.trans (regular.degree_eq 0)
    exact ⟨G,grp,fin,deq,ord,S,hz,k,hs,(connection_diameter S hz hs (by omega)).mp diam⟩
  rintro ⟨G,grp,fin,deq,ord,S,hz,k,hs,full⟩
  exact ⟨G,grp,fin,deq,ord,S,hz,hs,k ▸ connection_regular S hz hs,
    (connection_diameter S hz hs (by omega)).mpr full⟩

#print axioms connection_regular
#print axioms connection_two_steps
#print axioms connection_diameter
#print axioms simple_graph_classification
end Green33FiniteDefectOne
