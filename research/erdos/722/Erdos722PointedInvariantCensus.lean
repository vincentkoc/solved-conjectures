import Erdos722InvariantCycleImages
import Mathlib.Data.Nat.Choose.Bounds

/-! A prescribed point reduces the degree of the stable-subset count by one. -/
namespace Erdos722.CriticalDirections
open Finset Equiv
open scoped Classical
noncomputable section
variable {X Y : Type*} [DecidableEq X] [Fintype X] [DecidableEq Y]

def subsetsThrough (O : Finset Y) (j : ℕ) : Finset (Finset Y) :=
  (range (j+1)).biUnion (fun i => O.powersetCard i)

theorem mem_subsetsThrough {O U : Finset Y} {j : ℕ} :
    U ∈ subsetsThrough O j ↔ U ⊆ O ∧ U.card ≤ j := by
  simp only [subsetsThrough,mem_biUnion,mem_range,mem_powersetCard]
  constructor
  · rintro ⟨i,hi,h,eqi⟩
    exact ⟨h,by omega⟩
  · rintro ⟨h,le⟩
    exact ⟨_,by omega,h,rfl⟩

theorem subsetsThrough_bound (O : Finset Y) (j v : ℕ) (hv : 1 ≤ v) (ho : O.card ≤ v) :
    (subsetsThrough O j).card ≤ (j+1)*v^j := by
  calc
    _ ≤ ∑ i ∈ range (j+1), (O.powersetCard i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range (j+1), v^j := by
      apply sum_le_sum
      intro i hi
      rw [card_powersetCard]
      exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left ho i).trans
        (Nat.pow_le_pow_right hv (by simpa using mem_range.mp hi)))
    _ = _ := by simp

def stableBlocks (s : Perm X) (k : ℕ) : Finset (Finset X) :=
  ((univ : Finset X).powersetCard k).filter (fun U => U.map s.toEmbedding = U)

theorem stableBlocks_spec (s : Perm X) (k : ℕ) (U : Finset X) :
    U ∈ stableBlocks s k ↔ U.card = k ∧ U.map s.toEmbedding = U := by
  simp [stableBlocks]

omit [DecidableEq X] in
private theorem label_subset (s : Perm X) (U : Finset X) :
    orbitLabels s U ⊆ orbitLabels s univ := image_subset_image (subset_univ U)

theorem stableBlocks_count (s : Perm X) (free : ∀ x,s x ≠ x) (r : ℕ)
    (hv : 1 ≤ Fintype.card X) :
    (stableBlocks s (2*r)).card ≤ (r+1)*(Fintype.card X)^r := by
  let O := orbitLabels s univ
  have hO : O.card ≤ Fintype.card X := card_image_le.trans_eq card_univ
  apply le_trans _ (subsetsThrough_bound O r _ hv hO)
  apply card_le_card_of_injOn (orbitLabels s)
  · intro U hu
    obtain ⟨sz,st⟩ := (stableBlocks_spec ..).mp hu
    have d := double_labels_le s free st
    exact mem_subsetsThrough.mpr ⟨label_subset ..,by omega⟩
  · intro U hu V hv' e
    exact stable_labels_injective s ((stableBlocks_spec ..).mp hu).2 ((stableBlocks_spec ..).mp hv').2 e

theorem stableBlocks_point_count (s : Perm X) (free : ∀ x,s x ≠ x) (r : ℕ) (x : X) :
    ((stableBlocks s (2*r)).filter (fun U => x ∈ U)).card ≤
      (r+1)*(Fintype.card X)^(r-1) := by
  let O := orbitLabels s univ
  let a := signature s x
  have hO : O.card ≤ Fintype.card X := card_image_le.trans_eq card_univ
  have hv : 1 ≤ Fintype.card X := @Fintype.card_pos X _ ⟨x⟩
  refine le_trans ?_ ((subsetsThrough_bound O (r-1) _ hv hO).trans (Nat.mul_le_mul_right _ (by omega)))
  apply card_le_card_of_injOn (fun U => (orbitLabels s U).erase a)
  · intro U hu
    obtain ⟨hb,hx⟩ := mem_filter.mp hu
    obtain ⟨sz,st⟩ := (stableBlocks_spec ..).mp hb
    have d := double_labels_le s free st
    have am : a ∈ orbitLabels s U := mem_image_of_mem _ hx
    apply mem_subsetsThrough.mpr
    refine ⟨(erase_subset ..).trans (label_subset ..),?_⟩
    rw [card_erase_of_mem am]
    omega
  · intro U hu V hv' e
    obtain ⟨ub,ux⟩ := mem_filter.mp hu
    obtain ⟨vb,vx⟩ := mem_filter.mp hv'
    apply stable_labels_injective s ((stableBlocks_spec ..).mp ub).2 ((stableBlocks_spec ..).mp vb).2
    have au : a ∈ orbitLabels s U := mem_image_of_mem _ ux
    have av : a ∈ orbitLabels s V := mem_image_of_mem _ vx
    calc
      orbitLabels s U = insert a ((orbitLabels s U).erase a) := (insert_erase au).symm
      _ = insert a ((orbitLabels s V).erase a) := congrArg (insert a) e
      _ = _ := insert_erase av

#print axioms mem_subsetsThrough
#print axioms subsetsThrough_bound
#print axioms stableBlocks_spec
#print axioms stableBlocks_count
#print axioms stableBlocks_point_count
end
end Erdos722.CriticalDirections
