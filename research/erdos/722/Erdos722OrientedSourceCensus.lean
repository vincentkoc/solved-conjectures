import Erdos722ExposedPartialBlockPairs
import Erdos722RegularPairTargets

/-! Choose one orientation of every disjoint pair of blocks and bound the missing intersecting
pairs using the point links of a partial design. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv HigherRegularPacking
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def blockIndex (A : Finset X) := (Fintype.equivFin (Finset X) A).val

omit [DecidableEq X] in
theorem block_index_injective : Function.Injective (blockIndex (X:=X)) := fun _ _ h =>
  (Fintype.equivFin (Finset X)).injective (Fin.ext h)

def orderedDisjoint (D : Finset (Finset X)) := (D ×ˢ D).filter fun z => Disjoint z.1 z.2

def orientedSources (D : Finset (Finset X)) :=
  (orderedDisjoint D).filter fun z => blockIndex z.1<blockIndex z.2

theorem oriented_source_data (D : Finset (Finset X)) {z : Finset X × Finset X} (hz : z∈orientedSources D) :
    (z.1∈D ∧ z.2∈D) ∧ Disjoint z.1 z.2 ∧ z.swap∉orientedSources D := by
  obtain ⟨h,o⟩ := mem_filter.mp hz
  obtain ⟨b,d⟩ := mem_filter.mp h
  exact ⟨mem_product.mp b,d,fun rev => Nat.lt_asymm o (mem_filter.mp rev).2⟩

theorem orientation_partition {k : ℕ} (kp : 0<k) (D : Finset (Finset X))
    (uniform : ∀ A∈D,A.card=k) : 2*(orientedSources D).card=(orderedDisjoint D).card := by
  let W := orderedDisjoint D
  let P := orientedSources D
  let lt (z : Finset X × Finset X) := blockIndex z.1<blockIndex z.2
  have src (z : Finset X × Finset X) (h : z∈W) : z.1∈D ∧ z.2∈D := mem_product.mp (mem_filter.mp h).1
  have sw (z : Finset X × Finset X) (h : z∈W) : z.swap∈W :=
    mem_filter.mpr ⟨mem_product.mpr ⟨(src z h).2,(src z h).1⟩,(mem_filter.mp h).2.symm⟩
  have ne (z : Finset X × Finset X) (h : z∈W) : blockIndex z.1≠blockIndex z.2 := by
    intro eq
    have same := block_index_injective eq
    have d := (mem_filter.mp h).2
    change Disjoint z.1 z.2 at d
    rw [same] at d
    have empty : z.2=∅ := disjoint_self.mp d
    have n := uniform _ (src z h).2
    rw [empty,card_empty] at n
    omega
  have opp : (W.filter fun z => ¬lt z).card=P.card := by
    apply card_nbij' Prod.swap Prod.swap
    · intro z h
      obtain ⟨hz,o⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨sw z hz,lt_of_le_of_ne (Nat.le_of_not_gt o) (ne z hz).symm⟩
    · intro z h
      obtain ⟨hz,o⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨sw z hz,Nat.not_lt_of_ge o.le⟩
    · intro _ _;rfl
    · intro _ _;rfl
  have part := card_filter_add_card_filter_not (s:=W) (p:=lt)
  change P.card+(W.filter fun z => ¬lt z).card=W.card at part
  rw [opp] at part
  change 2*P.card=W.card
  omega

theorem source_point_bound {r k : ℕ} (hr : 0<r) (rk : r≤k) (D : Finset (Finset X))
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (x : X) :
    (D.filter fun A => x∈A).card≤(Fintype.card X)^(r-1) := by
  have link := star_rank_count D uniform thin {x} (card_singleton x) hr
  have eq : D.filter (fun A => x∈A)=star D {x} := by ext;simp [HigherRegularPacking.star]
  rw [eq]
  have non : 0<(k-1).choose (r-1) := Nat.choose_pos (by omega)
  exact (Nat.le_mul_of_pos_right _ non).trans (link.trans
    ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)))

theorem oriented_source_census {r k : ℕ} (hr : 0<r) (rk : r≤k) (D : Finset (Finset X))
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) :
    2*(orientedSources D).card≤D.card^2 ∧
      D.card^2≤2*(orientedSources D).card+D.card*(k*(Fintype.card X)^(r-1)) := by
  let F := D ×ˢ D
  have row (A : Finset X) (hA : A∈D) : (D.filter fun B => ¬Disjoint A B).card≤k*(Fintype.card X)^(r-1) := by
    have cover : D.filter (fun B => ¬Disjoint A B)⊆A.biUnion (fun x => D.filter fun B => x∈B) := by
      intro B h
      obtain ⟨a,ins⟩ := not_disjoint_iff_nonempty_inter.mp (mem_filter.mp h).2
      exact mem_biUnion.mpr ⟨a,(mem_inter.mp ins).1,mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_inter.mp ins).2⟩⟩
    exact ((card_le_card cover).trans card_biUnion_le).trans
      ((sum_le_sum (fun x _ => source_point_bound hr rk D uniform thin x)).trans_eq (by simp [uniform A hA]))
  have touch : (F.filter fun z => ¬Disjoint z.1 z.2).card≤D.card*(k*(Fintype.card X)^(r-1)) := by
    have split : (F.filter fun z => ¬Disjoint z.1 z.2).card=∑ A∈D,(D.filter fun B => ¬Disjoint A B).card := by
      simp only [F,card_filter,sum_product]
    rw [split]
    exact (sum_le_sum row).trans_eq (by simp)
  have part := card_filter_add_card_filter_not (s:=F) (p:=fun z => Disjoint z.1 z.2)
  have raw : F.card=D.card^2 := by rw [pow_two];exact card_product ..
  change (orderedDisjoint D).card+_=F.card at part
  rw [←orientation_partition (by omega) D uniform,raw] at part
  omega

#print axioms blockIndex
#print axioms block_index_injective
#print axioms orderedDisjoint
#print axioms orientedSources
#print axioms oriented_source_data
#print axioms orientation_partition
#print axioms source_point_bound
#print axioms oriented_source_census
end
end Erdos722.OddRegularPoisson
