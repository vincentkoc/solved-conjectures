import Mathlib.Tactic

/-! Counting the orbits represented in a stable subset of a fixed-point-free permutation.
Two points receive the same label when they lie in exactly the same stable subsets. -/
namespace Erdos722.CriticalDirections
open Finset Equiv
open scoped Classical
noncomputable section
variable {X : Type*}

def signature (s : Perm X) (x : X) : Set (Finset X) :=
  {U | U.map s.toEmbedding = U ∧ x ∈ U}

theorem stable_mem_apply (s : Perm X) {U : Finset X} (h : U.map s.toEmbedding = U)
    (x : X) : s x ∈ U ↔ x ∈ U := by
  conv_lhs => rw [← h]
  exact mem_map' (f := s.toEmbedding)

theorem signature_apply (s : Perm X) (x : X) : signature s (s x) = signature s x := by
  ext U
  change (_ ∧ s x ∈ U) ↔ (_ ∧ x ∈ U)
  exact ⟨fun ⟨h,hx⟩ => ⟨h,(stable_mem_apply s h x).mp hx⟩,
    fun ⟨h,hx⟩ => ⟨h,(stable_mem_apply s h x).mpr hx⟩⟩

def orbitLabels (s : Perm X) (U : Finset X) : Finset (Set (Finset X)) :=
  U.image (signature s)

theorem mem_orbitLabels (s : Perm X) {U : Finset X} (h : U.map s.toEmbedding = U)
    (x : X) : signature s x ∈ orbitLabels s U ↔ x ∈ U := by
  constructor
  · intro hx
    obtain ⟨y,hy,e⟩ := mem_image.mp hx
    have hmem : U ∈ signature s y := ⟨h,hy⟩
    rw [e] at hmem
    exact hmem.2
  · exact mem_image_of_mem _

theorem stable_labels_injective (s : Perm X) {U V : Finset X}
    (hu : U.map s.toEmbedding = U) (hv : V.map s.toEmbedding = V)
    (eqv : orbitLabels s U = orbitLabels s V) : U = V := by
  ext x
  rw [← mem_orbitLabels s hu x, eqv, mem_orbitLabels s hv x]

theorem double_labels_le (s : Perm X) (free : ∀ x,s x ≠ x) {U : Finset X}
    (h : U.map s.toEmbedding = U) : 2 * (orbitLabels s U).card ≤ U.card := by
  let q := signature s
  have fibre (b) (hb : b ∈ U.image q) : 2 ≤ (U.filter (fun x => q x = b)).card := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    apply one_lt_card.mpr
    exact ⟨s x,mem_filter.mpr ⟨(stable_mem_apply s h x).mpr hx,signature_apply s x⟩,
      x,mem_filter.mpr ⟨hx,rfl⟩,free x⟩
  calc
    2 * (orbitLabels s U).card = ∑ _b ∈ U.image q, 2 := by simp [orbitLabels,q,Nat.mul_comm]
    _ ≤ ∑ b ∈ U.image q, (U.filter (fun x => q x = b)).card := sum_le_sum fibre
    _ = U.card := (card_eq_sum_card_image q U).symm

#print axioms stable_mem_apply
#print axioms signature_apply
#print axioms mem_orbitLabels
#print axioms stable_labels_injective
#print axioms double_labels_le
end
end Erdos722.CriticalDirections
