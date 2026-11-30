import CunninghamJonesLocalTranspositions

/-! Compare actions on roots through chosen splitting-field embeddings into a local extension. -/
namespace CunninghamChain.JonesJointFields
open Polynomial MulAction JonesMonodromy
open scoped Classical
noncomputable section
variable {F D L : Type*} [Field F] [Field D] [Field L] [Algebra F D] [Algebra D L]
  [Algebra F L] [IsScalarTower F D L]

theorem fixes_split_factor {q : F[X]} (sp : (q.map (algebraMap F D)).Splits)
    (j : q.SplittingField →ₐ[F] L) (σ : Gal(L/D)) (g : q.Gal)
    (compat : ∀ x, j (g x)=σ (j x)) : g=1 := by
  apply Gal.ext
  intro x hx
  have root := rootSet_mapsTo j hx
  rw [←sp.image_rootSet (IsScalarTower.toAlgHom F D L)] at root
  obtain ⟨y,_,hy⟩ := root
  apply j.injective
  change j (g x)=j x
  rw [compat,←hy]
  exact σ.commutes y

theorem swap_on_ramified_factor {p : F[X]} (sep : p.Separable)
    (j : p.SplittingField →ₐ[F] L) (σ : Gal(L/D)) (g : p.Gal)
    (compat : ∀ x, j (g x)=σ (j x)) (moves : ∃ x∈p.rootSet L, σ x≠x)
    (S : Finset D) (roots : ∀ x∈S, x∈p.rootSet D) (sz : p.natDegree≤S.card+2) :
    (toPermHom p.Gal (p.rootSet p.SplittingField) g).IsSwap := by
  let τ := toPermHom p.Gal (p.rootSet p.SplittingField) g
  have onto := (SplittingField.splits p).image_rootSet j
  have ne : τ≠1 := by
    intro one
    obtain ⟨x,rx,move⟩ := moves
    rw [←onto] at rx
    obtain ⟨y,hy,rfl⟩ := rx
    apply move
    rw [←compat]
    exact congrArg j (congrArg Subtype.val (Equiv.congr_fun one ⟨y,hy⟩))
  let ι := IsScalarTower.toAlgHom F D L
  have lift (x : S) : ∃ y∈p.rootSet p.SplittingField, j y=ι x.val := by
    have mem := rootSet_mapsTo ι (roots x.val x.2)
    rwa [←onto] at mem
  let e : S ↪ p.rootSet p.SplittingField :=
    ⟨fun x => ⟨(lift x).choose,(lift x).choose_spec.1⟩,by
      intro x y eq
      have same : (lift x).choose=(lift y).choose := congrArg (fun z : p.rootSet p.SplittingField => z.val) eq
      exact Subtype.ext (ι.injective (((lift x).choose_spec.2.symm.trans (congrArg j same)).trans
        (lift y).choose_spec.2))⟩
  apply swap_of_fixed_embedding τ ne e
  · intro x
    apply Subtype.ext
    apply j.injective
    change j (g (lift x).choose)=j (lift x).choose
    rw [compat,(lift x).choose_spec.2]
    exact σ.commutes x.val
  · rwa [card_rootSet_eq_natDegree sep (SplittingField.splits p),Fintype.card_coe]

#print axioms fixes_split_factor
#print axioms swap_on_ramified_factor
end
end CunninghamChain.JonesJointFields
