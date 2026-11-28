import Erdos722DistinctFlatBlocks
import Erdos722JointFillingProduct

/-! # Zero sets of elements fixing the same Latin filling -/
namespace Erdos722.PathTransport
open Finset QuadCompletion FourPoint BinaryFlats LatinFillings
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

theorem mem_zero_sites {d : ℕ} {t : Cube d → Fibre} {x : Cube d} :
    x∈zeroSites t ↔ t x=0 := by simp [zeroSites]

private theorem proper_zeros {d : ℕ} {t : Cube d → Fibre} (ne : t≠0) :
    zeroSites t⊂univ := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,?_⟩
  intro full
  apply ne
  funext x
  exact mem_zero_sites.mp (full ▸ mem_univ x)

private theorem univ_closed (d : ℕ) : Closed (univ : Finset (Cube d)) :=
  fun _ _ _ _ _ _ => mem_univ _

theorem zero_dichotomy {q : ℕ} {t : Cube (q+1) → Fibre} (ne : t≠0) (closed : Closed (zeroSites t)) :
    (zeroSites t).card=2^q ∨ 4*(zeroSites t).card≤2^(q+1) := by
  let C := zeroSites t
  have half := double_card_le_of_proper closed (univ_closed _) (proper_zeros ne)
  rw [card_univ] at half
  change 2*C.card≤Fintype.card (Cube (q+1)) at half
  simp only [Cube,Fintype.card_fun,ZMod.card,Fintype.card_fin,pow_succ] at half
  by_cases empty : C.Nonempty
  · have power := closed_card_power closed empty
    change C.card=2^Nat.log 2 C.card at power
    let r := Nat.log 2 C.card
    change C.card=2^r at power
    have rle : 2^r≤2^q := by omega
    have rank : r≤q := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp rle
    by_cases eq : r=q
    · left;exact power.trans (congrArg (2^·) eq)
    · right
      have le := Nat.pow_le_pow_right (by decide : 0<2) (by omega : r+1≤q)
      change 4*C.card≤2^(q+1)
      change 2^(r+1)≤2^q at le
      rw [pow_succ] at le ⊢
      omega
  · right
    change 4*C.card≤_
    simp [not_nonempty_iff_eq_empty.mp empty]

theorem preserves_add {d : ℕ} (M : Matching (Cube d)) {a : AllFillings d} {t u : Cube d → Fibre}
    (ht : Preserves M t a) (hu : Preserves M u a) : Preserves M (t+u) a := by
  apply (preserves_iff_local ..).mpr
  intro B x hx
  have h := (preserves_iff_local M a u).mp hu B _ ((preserves_iff_local M a t).mp ht B x hx)
  change accepts _ (x+(localShift t B+localShift u B))
  rwa [←add_assoc]

/-- If two distinct translations with the same hyperplane of zeros fix one filling,
their nonzero values are distinct at every site outside that hyperplane. -/
theorem pointwise_independent {q : ℕ} (M : Matching (Cube (q+1))) {t u : Cube (q+1) → Fibre}
    (different : t≠u) (common : zeroSites t=zeroSites u) (sz : (zeroSites t).card=2^q)
    (pos : 0<pairCount M t u) : ∀ x, t x≠0 → t x≠u x := by
  obtain ⟨a,ht,hu⟩ := (Nat.card_pos_iff.mp pos).1
  have closed (v : Cube (q+1) → Fibre) (h : Preserves M v a) : Closed (zeroSites v) :=
    zero_closed_of_fixed (M:=M) (Nat.card_pos_iff.mpr ⟨⟨⟨a,h⟩⟩,inferInstance⟩)
  have ne : t+u≠0 := by
    intro eq
    apply different
    funext x
    apply add_right_cancel (b:=u x)
    exact (congrFun eq x).trans (fibre_double (u x)).symm
  let C := zeroSites t
  let D := zeroSites (t+u)
  have sub : C⊆D := by
    intro x hx
    change x∈zeroSites t at hx
    have a := mem_zero_sites.mp hx
    have b := mem_zero_sites.mp (common ▸ hx)
    exact mem_zero_sites.mpr (by change t x+u x=0;rw [a,b,zero_add])
  have eq : C=D := by
    by_contra diff
    have le := double_card_le_of_proper (closed t ht) (closed _ (preserves_add M ht hu))
      (Finset.ssubset_iff_subset_ne.mpr ⟨sub,diff⟩)
    have lt := card_lt_card (proper_zeros ne)
    change D.card<_ at lt
    simp only [card_univ,Cube,Fintype.card_fun,ZMod.card,Fintype.card_fin,pow_succ] at lt
    change 2*(zeroSites t).card≤D.card at le
    rw [sz] at le
    omega
  intro x nonzero same
  apply nonzero
  apply mem_zero_sites.mp
  change x∈C
  rw [eq]
  exact mem_zero_sites.mpr (by change t x+u x=0;rw [same,fibre_double])

#print axioms mem_zero_sites
#print axioms zero_dichotomy
#print axioms preserves_add
#print axioms pointwise_independent
end
end Erdos722.PathTransport
