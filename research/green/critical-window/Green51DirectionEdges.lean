import Green51MatchingProfiles

/-! # A disjoint count of forbidden two-point rows for any set of directions -/

open scoped Pointwise

namespace Green51PoissonRows
open Finset Green51MatchingProfiles
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

def pairs (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  univ.filter fun B => B.card=2

def edges (u : V) := (pairs V).filter fun B => u∈B+B

theorem unique_edge_sum {B : Finset V} (sz : B.card=2) {u v : V} (hu : u≠0) (hv : v≠0)
    (uB : u∈B+B) (vB : v∈B+B) : u=v := by
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp sz
  have one {w : V} (hw : w≠0) (h : w∈({a,b}:Finset V)+{a,b}) : w=a+b := by
    obtain ⟨x,hx,y,hy,eq⟩ := mem_add.mp h
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      simp_all [ZModModule.add_self,add_comm]
  exact (one hu uB).trans (one hv vB).symm

theorem edges_disjoint {u v : V} (hu : u≠0) (hv : v≠0) (uv : u≠v) :
    Disjoint (edges u) (edges v) := by
  apply disjoint_left.mpr
  intro B h g
  obtain ⟨inPairs,h₁⟩ := mem_filter.mp h
  exact uv (unique_edge_sum (mem_filter.mp inPairs).2 hu hv h₁ (mem_filter.mp g).2)

theorem pairs_card : (pairs V).card=(Fintype.card V).choose 2 := by
  classical
  have eq : pairs V=(univ : Finset V).powersetCard 2 := by ext B; simp [pairs]
  simp [eq]

theorem edges_card {u : V} (ne : u≠0) (m : ℕ) (ord : Fintype.card V=2*m) :
    (edges u).card=m := by
  classical
  have s : (pairs V).filter (fun B => u∉B+B) = slice u 2 := by
    ext B
    simp [pairs,slice,and_comm]
  have h := card_filter_add_card_filter_not (s:=pairs V) (fun B => u∈B+B)
  rw [s,matching_profile u ne,pairs_card,ord] at h
  change (edges u).card + (2*m/2).choose 2*2^2=(2*m).choose 2 at h
  have alg (a : ℕ) : 2*(a.choose 2)=a*(a-1) := by
    have t := Nat.choose_succ_right_eq a 1
    simpa [Nat.mul_comm] using t
  rw [show 2*m/2=m by omega] at h
  have p := alg (2*m)
  have z := alg m
  cases m with
  | zero => simpa using h
  | succ m =>
    simp only [Nat.succ_sub_one] at z
    rw [show 2*(m+1)-1=2*m+1 by omega] at p
    nlinarith

theorem forbidden_pairs (S : Finset V) (nz : 0∉S) (m : ℕ) (ord : Fintype.card V=2*m) :
    ((pairs V).filter (fun B => ∃ u∈S, u∈B+B)).card=S.card*m := by
  classical
  have iden : (pairs V).filter (fun B => ∃ u∈S, u∈B+B) = S.biUnion edges := by
    ext B
    simp only [mem_filter,mem_biUnion,edges]
    aesop
  rw [iden,card_biUnion]
  · calc
      _ = ∑ _u∈S,m := sum_congr rfl fun u hu => edges_card (u:=u) (by rintro rfl; exact nz hu) m ord
      _ = _ := by simp
  · intro u hu v hv ne
    exact edges_disjoint (by rintro rfl; exact nz hu) (by rintro rfl; exact nz hv) ne

end Green51PoissonRows

#print axioms Green51PoissonRows.pairs
#print axioms Green51PoissonRows.edges
#print axioms Green51PoissonRows.unique_edge_sum
#print axioms Green51PoissonRows.edges_disjoint
#print axioms Green51PoissonRows.pairs_card
#print axioms Green51PoissonRows.edges_card
#print axioms Green51PoissonRows.forbidden_pairs
