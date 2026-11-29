import Green51PrescribedSubbasisSizes
import Green51BalancedPartSizes
import Green51DisjointSubbasisBudget

/-! # Partitioning with floor and ceiling sizes while retaining a common target -/

open scoped Pointwise

open Finset Green50Downsets Green51SparseReliability Module
open scoped Classical Pointwise
namespace Green51ColouredSubbases

def balanced_packed {n : ℕ} (A : Finset (Cube n)) (b L t : ℕ) : Prop :=
  ∃ S : AffineSubspace (ZMod 2) (Cube n),(S:Set (Cube n)).Nonempty ∧
    n ≤ finrank (ZMod 2) S.direction+b ∧ ∃ C : Fin L → Finset (Cube n),
    univ.biUnion C=A ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
    ∀ i,(C i).card=balanced_quota A.card L i ∧ survives (C i) (S:Set (Cube n)).toFinset t

theorem balanced_implies_packed {n b L t : ℕ} {A : Finset (Cube n)} :
    balanced_packed A b L t → packed A b L t := by
  rintro ⟨S,live,dim,C,full,dis,stable⟩
  exact ⟨S,live,dim,C,full,dis,fun i => (stable i).2⟩

theorem balance_from_twice {n b L t : ℕ} {A : Finset (Cube n)} (hl : 0<L)
    (ok : packed A b (2*L) t) : balanced_packed A b L t := by
  obtain ⟨S,live,dim,C,full,dis,stable⟩ := ok
  exact ⟨S,live,dim,prescribe_cells hl full dis stable _ (quota_total _ _ hl) (quota_floor _ _)⟩

end Green51ColouredSubbases

#print axioms Green51ColouredSubbases.balanced_packed
#print axioms Green51ColouredSubbases.balanced_implies_packed
#print axioms Green51ColouredSubbases.balance_from_twice
