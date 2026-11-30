import Green39PuncturedCyclicGaps
import Green39TranslationRooting

/-! # Exact transfer from the uniform cyclic slice to its uniform spacing law -/

open Finset Green39OccupiedCuts Green39TranslationRooting Green39SliceExtensions
open Green39DirectedGapMarks Green39HoleGapMarginal Green39PuncturedCyclicGaps
open scoped Classical Pointwise

namespace Green39CyclicGapLaw

variable {p k : ℕ} [NeZero p]

private theorem invariant (S : Finset (ZMod p)) (z : ZMod p) (A : Finset (ZMod p)) :
    A+S ≠ univ → shift z A + S ≠ univ := by
  intro bad cover
  apply bad
  apply eq_univ_of_forall
  intro x
  have h : x+z ∈ shift z A+S := cover ▸ mem_univ _
  obtain ⟨a,ha,t,ht,eq⟩ := mem_add.mp h
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  exact mem_add.mpr ⟨b,hb,t,ht,by linear_combination eq⟩

private abbrev rootedSample (p k : ℕ) := {A : Finset (ZMod p) // A.card=k ∧ 0∈A}

noncomputable def coordinates (room : k ≤ p) : rootedSample p k ≃ Green39CompositionSlack.slack p k :=
  (Green39RootedSampleCuts.equivalence p k).trans (Green39CompositionSlack.equivalence room)

theorem reads (room : k ≤ p) (A : rootedSample p k) {m t : ℕ} (hole : t < m) (fits : m < p) :
    A.1+(progression 1 m).erase (t:ZMod p) ≠ univ ↔
      ∃ i : Fin k, obstruction m t ((coordinates room A).1 i) ((coordinates room A).1 (finRotate k i)) := by
  let c := Green39RootedSampleCuts.equivalence p k A
  have back : samples c.1=A.1 := by
    rw [← decoded]
    exact congrArg Subtype.val ((Green39RootedSampleCuts.equivalence p k).symm_apply_apply A)
  rw [← back]
  exact indexed c.1 c.2 hole fits

/-- Every failing cyclic sample contributes `k` rootings; conversely each failing
spacing profile has one rooting at every translate of the origin. -/
theorem count_fail (room : k ≤ p) {m t : ℕ} (hole : t < m) (fits : m < p) :
    (good (fun A : Finset (ZMod p) => A+(progression 1 m).erase (t:ZMod p)≠univ) k).card*k =
      p * (((univ : Finset (Fin k)).finsuppAntidiag (p-k)).filter (fun f =>
        ∃ i : Fin k, obstruction m t (f i) (f (finRotate k i)))).card := by
  let S := (progression 1 m).erase (t:ZMod p)
  let P := fun A : Finset (ZMod p) => A+S≠univ
  have rr := root_count P k (invariant S)
  rw [ZMod.card] at rr
  refine rr.trans (congrArg (p*·) ?_)
  let R := good (fun A : Finset (ZMod p) => P A ∧ 0∈A) k
  let root (A : Finset (ZMod p)) (h : A∈R) : rootedSample p k :=
    ⟨A,(mem_good.mp h).1,(mem_good.mp h).2.2⟩
  apply card_bij (fun A h => (coordinates room (root A h)).1)
  · intro A h
    exact mem_filter.mpr ⟨(coordinates room (root A h)).2,
      (reads room (root A h) hole fits).mp (mem_good.mp h).2.1⟩
  · intro A ha B hb eq
    exact congrArg Subtype.val ((coordinates room).injective (Subtype.ext eq))
  · intro f hf
    obtain ⟨hf, bad⟩ := mem_filter.mp hf
    let B := (coordinates room).symm ⟨f,hf⟩
    have rb : coordinates room B=⟨f,hf⟩ := (coordinates room).apply_symm_apply _
    have fail : P B.1 := (reads room B hole fits).mpr (by simpa only [rb] using bad)
    have includes : B.1 ∈ R := mem_good.mpr ⟨B.2.1,fail,B.2.2⟩
    exact ⟨B.1,includes,congrArg Subtype.val rb⟩

#print axioms coordinates
#print axioms reads
#print axioms count_fail

end Green39CyclicGapLaw
