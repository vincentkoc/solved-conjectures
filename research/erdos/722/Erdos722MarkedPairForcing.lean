import Erdos722OrderedBlockPairOrbit
import Erdos722ConditionedPairFibre

/-! A relabelling of a marked pair can be confined to any set containing the two source and target blocks. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv PoissonOverlap
noncomputable section
variable {X : Type*} [DecidableEq X]

theorem supported_pair_relabelling {U A B C D : Finset X}
    (ha : A⊆U) (hb : B⊆U) (hc : C⊆U) (hd : D⊆U)
    (ac : A.card=C.card) (bd : B.card=D.card) (rank : (B∩A).card=(D∩C).card) :
    ∃ g : Perm X,(∀ x∉U,g x=x) ∧ A.map g.toEmbedding=C ∧ B.map g.toEmbedding=D := by
  classical
  let cut (S : Finset X) := S.subtype (fun x => x∈U)
  let inc : U ↪ X := Function.Embedding.subtype _
  have restore (S : Finset X) (hs : S⊆U) : (cut S).map inc=S :=
    subtype_map_of_mem fun _ hx => hs hx
  have count (S : Finset X) (hs : S⊆U) : (cut S).card=S.card := by
    simpa only [card_map] using congrArg Finset.card (restore S hs)
  have overlap (S T : Finset X) (hs : S⊆U) (ht : T⊆U) :
      (cut S∩cut T).card=(S∩T).card := by
    have eq : (cut S∩cut T).map inc=S∩T := by rw [map_inter,restore S hs,restore T ht]
    simpa only [card_map] using congrArg Finset.card eq
  obtain ⟨u,first,second⟩ := (GlobalOverlap.pair_orbit_iff (cut A) (cut B) (cut C) (cut D)).mpr
    ⟨(count A ha).trans (ac.trans (count C hc).symm),
      (count B hb).trans (bd.trans (count D hd).symm),
      (overlap B A hb ha).trans (rank.trans (overlap D C hd hc).symm)⟩
  let g := Perm.ofSubtype u
  have lift (S T : Finset X) (hs : S⊆U) (ht : T⊆U) (hit : (cut S).map u.toEmbedding=cut T) :
      S.map g.toEmbedding=T := by
    calc
      _ = ((cut S).map inc).map g.toEmbedding := by rw [restore S hs]
      _ = ((cut S).map u.toEmbedding).map inc := by
        rw [map_map,map_map]
        congr 1
        ext x
        exact Perm.ofSubtype_apply_of_mem u x.property
      _ = T := by rw [hit,restore T ht]
  exact ⟨g,fun x hx => Perm.ofSubtype_apply_of_not_mem u hx,
    lift A C ha hc first,lift B D hb hd second⟩

private theorem local_pair_transport (A B C D : Finset X)
    (h : A.card=C.card ∧ B.card=D.card ∧ (B∩A).card=(D∩C).card) :
    ∃ g : Perm X,(∀ x∉(A∪B)∪(C∪D),g x=x) ∧ A.map g.toEmbedding=C ∧ B.map g.toEmbedding=D :=
  supported_pair_relabelling
    (subset_trans subset_union_left subset_union_left) (subset_trans subset_union_right subset_union_left)
    (subset_trans subset_union_left subset_union_right) (subset_trans subset_union_right subset_union_right)
    h.1 h.2.1 h.2.2

def markedMover (A B C D : Finset X) : Perm X :=
  if h : A.card=C.card ∧ B.card=D.card ∧ (B∩A).card=(D∩C).card then
    Classical.choose (local_pair_transport A B C D h) else 1

theorem markedMover_spec {A B C D : Finset X}
    (h : A.card=C.card ∧ B.card=D.card ∧ (B∩A).card=(D∩C).card) :
    (∀ x∉(A∪B)∪(C∪D),markedMover A B C D x=x) ∧
      A.map (markedMover A B C D).toEmbedding=C ∧ B.map (markedMover A B C D).toEmbedding=D := by
  rw [markedMover,dif_pos h]
  exact Classical.choose_spec (local_pair_transport A B C D h)

def forceMarked (A B C D : Finset X) (g : Perm X) : Perm X :=
  markedMover (A.map g.toEmbedding) (B.map g.toEmbedding) C D * g

omit [DecidableEq X] in
private theorem image_mul (S : Finset X) (u g : Perm X) :
    S.map (u*g).toEmbedding=(S.map g.toEmbedding).map u.toEmbedding := by rw [map_map];rfl

theorem force_marked_images {A B C D : Finset X}
    (h : A.card=C.card ∧ B.card=D.card ∧ (B∩A).card=(D∩C).card) (g : Perm X) :
    A.map (forceMarked A B C D g).toEmbedding=C ∧ B.map (forceMarked A B C D g).toEmbedding=D := by
  have hs : (A.map g.toEmbedding).card=C.card ∧ (B.map g.toEmbedding).card=D.card ∧
      (B.map g.toEmbedding∩A.map g.toEmbedding).card=(D∩C).card := by
    simpa only [card_map,←map_inter] using h
  simpa only [forceMarked,image_mul] using (markedMover_spec hs).2

variable [Fintype X]

/-- Forcing a target pair has the uniform conditional law on each original marked-image fibre. -/
theorem forced_marked_fibre_sum (A B C D E F : Finset X)
    (h : C.card=E.card ∧ D.card=F.card ∧ (D∩C).card=(F∩E).card) (f : Perm X → ℝ) :
    ∑ g∈pairFibre A C B D,f (forceMarked A B E F g) = ∑ g∈pairFibre A E B F,f g := by
  classical
  let u := markedMover C D E F
  have e : C.map u.toEmbedding=E := (markedMover_spec h).2.1
  have d : D.map u.toEmbedding=F := (markedMover_spec h).2.2
  have mem (g : Perm X) : g∈pairFibre A C B D ↔ u*g∈pairFibre A E B F := by
    simp only [pairFibre,imageFibre,mem_filter,mem_univ,true_and,image_mul,←e,←d,map_inj]
  calc
    _ = ∑ g∈pairFibre A C B D,f (u*g) := by
      apply sum_congr rfl
      intro g hg
      have a : A.map g.toEmbedding=C := (mem_filter.mp (mem_filter.mp hg).1).2
      have b : B.map g.toEmbedding=D := (mem_filter.mp hg).2
      simp only [forceMarked,a,b,u]
    _ = _ := by
      apply sum_nbij' (u*·) (u⁻¹*·) _ _ _ _ (fun _ _ => rfl)
      · intro g hg; exact (mem g).mp hg
      · intro g hg; apply (mem _).mpr; simpa using hg
      · intro g _; simp
      · intro g _; simp

#print axioms supported_pair_relabelling
#print axioms markedMover
#print axioms markedMover_spec
#print axioms forceMarked
#print axioms force_marked_images
#print axioms forced_marked_fibre_sum
end
end Erdos722.OddRegularPoisson
