import Green74NormalizedSquareSites
import Green74ProjectivePlaneCap
import Green74IntegralChartPlanes

/-! A normalized family gives a subset of the original integer grid. -/

namespace Green74SquareSitePacking

open Finset Module Green74IntegralChartPlanes Green74SquareRootCap

/-- Pack an injective affine family of square-root sites in the prime grid. -/
theorem packing {p : ℕ} [Fact p.Prime] {F ι : Type*} [Field F] [Algebra (ZMod p) F]
    [FiniteDimensional (ZMod p) F] [Fintype ι]
    (degree : finrank (ZMod p) F=5) {t : F} (ht : 5 ≤ (minpoly (ZMod p) t).natDegree)
    (two : (2:ZMod p) ≠ 0) (e : F ≃ₗ[ZMod p] ZMod p × (Fin 4 → ZMod p))
    (y : ι → Fin 4 → ZMod p) (injY : Function.Injective y)
    (site : ∀ i, Site (ZMod p) t (e.symm (1,y i))) :
    ∃ A ⊆ Fintype.piFinset (fun _ : Fin 4 => Icc 1 p),
      A.card = Fintype.card ι ∧ Green74.NoFiveCoplanar A := by
  classical
  let P (i : ι) := point (y i)
  let A := univ.image P
  have injP : Function.Injective P := inj.comp injY
  refine ⟨A,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact in_grid _
  · exact (card_image_of_injective _ injP).trans (card_univ)
  · intro s sub five cop
    let q : Fin 5 ≃ s := (s.equivFinOfCardEq five).symm
    have labels (i : Fin 5) : ∃ j : ι, P j = (q i).1 := by
      obtain ⟨j,_,h⟩ := mem_image.mp (sub (q i).2)
      exact ⟨j,h⟩
    choose f hf using labels
    have fi : Function.Injective f := by
      intro i j eq
      apply q.injective
      exact Subtype.ext (by rw [←hf i,←hf j,eq])
    have rangeEq : (Set.range fun i => Green74.embed (P (f i))) =
        Green74.embed '' (s : Set (Fin 4 → ℕ)) := by
      ext v
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨_,(q i).2,congrArg Green74.embed (hf i).symm⟩
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨i,hi⟩ := q.surjective ⟨x,hx⟩
        exact ⟨i,congrArg Green74.embed ((hf i).trans (congrArg Subtype.val hi))⟩
    rw [←rangeEq] at cop
    obtain ⟨U,dim,inside⟩ := homogenize (fun i => y (f i)) 0
      (differences (fun i => y (f i)) 0 cop)
    apply Green74ProjectivePlaneCap.excludes degree ht two
      (fun i => e.symm (1,y (f i))) (fun i => site (f i))
    · intro i eq
      have bad := congrArg (fun x => (e x).1) eq
      simp at bad
    · exact Green74NormalizedSquareSites.separated e (fun i => y (f i)) (injY.comp fi)
    · exact (Submodule.finrank_map_le e.symm.toLinearMap U).trans dim
    · exact fun i => ⟨_,inside i,rfl⟩

end Green74SquareSitePacking

#print axioms Green74SquareSitePacking.packing
