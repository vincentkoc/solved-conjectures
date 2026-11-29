import Green51OrbitPopulations
import Green51ElevenExtremalMass
import Green51MaximalAvoiderSizes
import Green51ZeroSumPlaneCount

/-! # The total number of labelled maximal avoiders in the eleven-cube -/

open Finset Green50Downsets Green51TenDimensions Green51SixteenSites Green51PerfectColumns
open Green51OrbitPopulations
open scoped Classical
namespace Green51Saturation
local notation "V" => Cube 11

noncomputable def saturated : Finset (Finset V) := univ.filter Maximal

private theorem mem_sat {A : Finset V} : A∈saturated ↔ Maximal A := by
  simp only [saturated,mem_filter,mem_univ,true_and]

private theorem split_card (s : Finset (Finset V)) (h : ∀A∈s,A.card∈({4,16,18}:Finset ℕ)) :
    s.card=((s.filter (fun A => A.card=4)).card+(s.filter (fun A => A.card=16)).card)+
      (s.filter (fun A => A.card=18)).card := by
  have q := Finset.card_eq_sum_card_fiberwise (s:=s) (t:=({4,16,18}:Finset ℕ)) (f:=Finset.card) h
  simpa [Nat.add_assoc] using q

theorem maximal_total : saturated.card=2776558895360841831265927514471355904 := by
  have spec (A) (h : A∈saturated) : A.card∈({4,16,18}:Finset ℕ) := by
    have m := mem_sat.mp h
    rcases (maximal_spectrum m.1).mp m with v|v|v <;> simp_all
  have four : saturated.filter (fun A => A.card=4)=planes := by
    ext A
    constructor
    · intro h
      obtain ⟨mem,c⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _,(maximal_small (by omega)).mp (mem_sat.mp mem)⟩
    · intro h
      obtain ⟨c,z⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_sat.mpr ((maximal_small (by omega)).mpr ⟨c,z⟩),c⟩
  have mid : saturated.filter (fun A => A.card=16)=layer 16 0 := by
    ext A
    constructor
    · intro h
      obtain ⟨mem,c⟩ := mem_filter.mp h
      have m := mem_sat.mp mem
      exact in_layer.mpr ⟨⟨c,m.1⟩,(maximal_iff_degree m.1).mp m⟩
    · intro h
      obtain ⟨⟨c,s⟩,d⟩ := in_layer.mp h
      exact mem_filter.mpr ⟨mem_sat.mpr ((maximal_iff_degree s).mpr d),c⟩
  have top : saturated.filter (fun A => A.card=18)=level 18 := by
    ext A
    constructor
    · intro h
      obtain ⟨mem,c⟩ := mem_filter.mp h
      exact in_level.mpr ⟨c,(mem_sat.mp mem).1⟩
    · intro h
      obtain ⟨c,safe⟩ := in_level.mp h
      exact mem_filter.mpr ⟨mem_sat.mpr ((maximal_spectrum safe).mpr (Or.inr (Or.inr c))),c⟩
  have p : (layer 16 0).card=2048281152315375121425684231723417600 := populations.1 2
  have t : (level 18).card=728277743045466709840243282390548480 :=
    (level_size 18).trans Green51ElevenCone.labelled_total
  rw [split_card saturated spec,four,mid,top,planes_card,p,t]

end Green51Saturation
#print axioms Green51Saturation.maximal_total
