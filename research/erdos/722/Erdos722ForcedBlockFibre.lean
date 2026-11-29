import Erdos722ProtectedSubsetRelabelling

/-! Conditioning a uniform point relabelling on a single prescribed block image. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv BlockRefinements
noncomputable section
variable {X : Type*} [DecidableEq X]

def mover (C B : Finset X) : Perm X :=
  if same : C.card = B.card then Classical.choose
    (exists_perm_within (U:=C∪B) subset_union_left subset_union_right same) else 1

theorem mover_spec {C B : Finset X} (same : C.card = B.card) :
    (∀ x∉C∪B, mover C B x = x) ∧ C.map (mover C B).toEmbedding = B := by
  rw [mover,dif_pos same]
  exact Classical.choose_spec (exists_perm_within (U:=C∪B) subset_union_left subset_union_right same)

def forceBlock (A B : Finset X) (g : Perm X) : Perm X := mover (A.map g.toEmbedding) B * g

omit [DecidableEq X] in
private theorem compose_image (A : Finset X) (u g : Perm X) :
    A.map (u*g).toEmbedding = (A.map g.toEmbedding).map u.toEmbedding := by rw [map_map];rfl

theorem force_image {A B : Finset X} (same : A.card=B.card) (g : Perm X) :
    A.map (forceBlock A B g).toEmbedding=B := by
  rw [forceBlock,compose_image]
  exact (mover_spec (by simpa using same : (A.map g.toEmbedding).card=B.card)).2

variable [Fintype X]
def imageFibre (A C : Finset X) := (univ : Finset (Perm X)).filter fun g => A.map g.toEmbedding=C

/-- Every source-image fibre gives exactly the same sum after forcing the desired target block. -/
theorem forced_fibre_sum (A C B : Finset X) (same : C.card=B.card) (f : Perm X → ℝ) :
    ∑ g∈imageFibre A C, f (forceBlock A B g) = ∑ g∈imageFibre A B, f g := by
  classical
  let u := mover C B
  have move : C.map u.toEmbedding=B := (mover_spec same).2
  have mem (g : Perm X) : g∈imageFibre A C ↔ u*g∈imageFibre A B := by
    simp only [imageFibre,mem_filter,mem_univ,true_and,compose_image,←move,map_inj]
  calc
    _ = ∑ g∈imageFibre A C, f (u*g) := by
      apply sum_congr rfl
      intro g hg
      have eq : A.map g.toEmbedding=C := (mem_filter.mp hg).2
      simp only [forceBlock,eq,u]
    _ = _ := by
      apply sum_nbij' (u*·) (u⁻¹*·) _ _ _ _ (fun _ _ => rfl)
      · intro g hg; exact (mem g).mp hg
      · intro g hg; apply (mem _).mpr; simpa using hg
      · intro g _; simp
      · intro g _; simp

#print axioms mover
#print axioms mover_spec
#print axioms forceBlock
#print axioms force_image
#print axioms imageFibre
#print axioms forced_fibre_sum
end
end Erdos722.PoissonOverlap
