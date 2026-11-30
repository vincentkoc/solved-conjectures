import Green51QuotientFibreTrials

/-! # Graph witnesses transported to quotient fibres in the original cube -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Module Green53BasisHoles
open scoped Classical

noncomputable def split (n r : ℕ) : Cube (n+r) ≃ₗ[ZMod 2] (Cube n × Cube r) :=
  LinearEquiv.ofFinrankEq _ _ (by simp [Cube,Module.finrank_prod])

noncomputable def graphQuot {n r : ℕ} (f : Hom n r) : Hom (n+r) r :=
  ((LinearMap.snd (ZMod 2) (Cube n) (Cube r))-f.comp (LinearMap.fst (ZMod 2) (Cube n) (Cube r))).comp
    (split n r).toLinearMap

theorem split_onto {n r : ℕ} (f : Hom n r) : Function.Surjective (graphQuot f) := by
  intro y
  exact ⟨(split n r).symm (0,y),by simp [graphQuot]⟩

noncomputable def splitTuple (n r k : ℕ) : (Fin k → Cube (n+r)) ≃ (Fin k → Cube n × Cube r) :=
  Equiv.piCongrRight fun _ => (split n r).toEquiv

theorem nonempty_gives_flat {n r k : ℕ} (a : Fin k → Cube (n+r))
    (ok : (witnesses (graph (n:=n) (r:=r)) (splitTuple n r k a)).Nonempty) :
    avoidsFlat r (univ.image a) := by
  obtain ⟨f,hf⟩ := ok
  have clean := (mem_filter.mp hf).2
  refine ⟨graphQuot f,split_onto f,0,?_⟩
  intro x hx hit
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have miss := mem_compl.mp (Fintype.mem_piFinset.mp clean i)
  apply miss
  apply (graph_nodes f _).mpr
  exact sub_eq_zero.mp hit

theorem failed_count (n r k : ℕ) :
    (univ.filter (fun a : Fin k → Cube (n+r) => ¬avoidsFlat r (univ.image a))).card≤
    (univ.filter (fun a : Fin k → Cube n × Cube r => (witnesses graph a).card=0)).card := by
  apply card_le_card_of_injOn (splitTuple n r k) _ (splitTuple n r k).injective.injOn
  intro a ha
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! h
  exact (mem_filter.mp ha).2 (nonempty_gives_flat a (card_pos.mp (Nat.pos_of_ne_zero h)))

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.split_onto
#print axioms Green51FixedCodimensionFlats.nonempty_gives_flat
#print axioms Green51FixedCodimensionFlats.failed_count
