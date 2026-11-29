import Green51FlatSamplingCounts

/-! # From Green's dimension guarantee to a flat count -/

open Finset Green50Downsets Green51TenDimensions Green51WitnessIncidence
open scoped Classical Pointwise
namespace Green51FlatDeletions

/-- A dimension guarantee after each deletion gives a lower bound on the initial number of flats. -/
theorem guaranteed_count {n r : ℕ} (high : 3≤r) {α : ℝ} (one : α≤1)
    (guarantee : r≤Green51.guaranteedMaxCosetDim n α) {A : Finset (Cube n)} (free : ¬FlatAt A 0)
    (h : ℕ) (density : α≤((A.card-h:ℕ):ℝ)/2^n) :
    A.card.choose h ≤ (flats r A).card*(A.card-2^(r+1)).choose h := by
  classical
  suffices hh : ∀R∈A.powersetCard h,1≤(flats r (A\R)).card by
    simpa using supersaturation free high h 1 hh
  intro R hr
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hr
  have dense : α≤((A\R).dens:ℝ) := by
    rw [Finset.nnratCast_dens,card_sdiff_of_subset sub,sz]
    simpa [Cube] using density
  obtain ⟨B,ba,L,W,a,p,_,_,_,k,inside⟩ :=
    (Green51LocalFlats.guaranteed_iff (by omega : 0<r) one).mp guarantee (A\R) dense
  apply card_pos.mpr
  refine ⟨p +ᵥ (W : Set (Cube n)),Set.mem_toFinset.mpr ?_⟩
  exact ⟨p,W,k,rfl,fun _ hz => add_subset_add ba ba (inside hz)⟩

end Green51FlatDeletions
#print axioms Green51FlatDeletions.guaranteed_count
