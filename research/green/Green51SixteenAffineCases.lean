import Green51SixteenMaximalWitness
import Green51SixteenRelationTypes

/-! # Representatives of the three sixteen-site affine types -/

open Finset Green50Downsets Green51PerfectColumns Green51GolayWitnesses Green51SixteenPhysical
open Green51TenDimensions Green51ShortenedCompletions Green51SeventeenSpectrum
open scoped Classical
namespace Green51SixteenCases
local notation "V" => Cube 11

def firstExtra : List ℕ := [1016,1510,1749,1867]
def secondExtra : List ℕ := [1016,247,366,1505]
def firstSeed := rows units ∪ rows firstExtra
def secondSeed := rows units ∪ rows secondExtra

private theorem safe_seventeen (rs : List ℕ) (c : (rows units ∪ rows rs).card=17)
    (passed : test 0 0 rs=true) (total : syndrome (rows units ∪ rows rs)∉rows units ∪ rows rs) :
    ¬∃p,FlatAt (rows units ∪ rows rs) p := by
  let A := rows units ∪ rows rs
  have large : 5≤A.card := by change 5≤(rows units ∪ rows rs).card;omega
  apply (Green51ElevenDeletions.affine_test A large).mpr
  refine ⟨avoids_of_certificate rs passed large,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro S h
  obtain ⟨hs,zero⟩ := mem_filter.mp h
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hs
  have ac : A.card=17 := c
  obtain ⟨x,eq⟩ := card_eq_one.mp (show (A\S).card=1 by rw [card_sdiff_of_subset sub,ac,size])
  have belonging : x∈A := sdiff_subset (eq ▸ mem_singleton_self x)
  have z := sum_sdiff sub (f:=id)
  change (∑y∈A\S,y)+syndrome S=syndrome A at z
  rw [eq,sum_singleton,zero,add_zero] at z
  exact total (z ▸ belonging)

private theorem from_extension (A : Finset V) (rs : List ℕ) (sub : A⊆rows units ∪ rows rs)
    (card : (rows units ∪ rows rs).card=17) (ok : test 0 0 rs=true)
    (total : syndrome (rows units ∪ rows rs)∉rows units ∪ rows rs) :
    (¬∃p,FlatAt A p) ∧ (subsets A 10).card=0 := by
  have safe := safe_seventeen rs card ok total
  refine ⟨fun ⟨p,h⟩ => safe ⟨p,Green51FlatSections.flat_mono sub h⟩,card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩
  intro S h
  obtain ⟨hs,z⟩ := mem_filter.mp h
  obtain ⟨inc,sz⟩ := mem_powersetCard.mp hs
  have hit : S∈tens (rows units ∪ rows rs) := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inc.trans sub,sz⟩,z⟩
  rw [Green51ElevenDeletions.no_tens card safe] at hit
  exact notMem_empty _ hit

set_option maxHeartbeats 700000 in
private theorem first_four : ((firstSeed.powersetCard 4).filter (fun S => syndrome S=syndrome firstSeed))=∅ := by
  decide +kernel

theorem first_type : firstSeed.card=16 ∧ (¬∃p,FlatAt firstSeed p) ∧
    (subsets firstSeed 10).card=0 ∧ (subsets firstSeed 12).card=0 := by
  have size : firstSeed.card=16 := by decide +kernel
  obtain ⟨safe,ten⟩ := from_extension firstSeed (427::firstExtra) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨size,safe,ten,card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩
  intro S hit
  obtain ⟨hs,zero⟩ := mem_filter.mp hit
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
  have z := sum_sdiff sub (f:=id)
  change syndrome (firstSeed\S)+syndrome S=syndrome firstSeed at z
  rw [zero,add_zero] at z
  have four : firstSeed\S∈(firstSeed.powersetCard 4).filter (fun T => syndrome T=syndrome firstSeed) :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset sub,size,sz]⟩,z⟩
  rw [first_four] at four
  exact notMem_empty _ four

theorem second_type : secondSeed.card=16 ∧ (¬∃p,FlatAt secondSeed p) ∧
    (subsets secondSeed 10).card=0 ∧ (subsets secondSeed 12).card=2 := by
  have size : secondSeed.card=16 := by decide +kernel
  obtain ⟨safe,ten⟩ := from_extension secondSeed (683::secondExtra) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let witness := rows [0,2,4,8,32,64,128,512,1016,247,1024,1505]
  have sub : witness⊆secondSeed ∧ witness.card=12 ∧ syndrome witness=0 := by decide +kernel
  have pos : 0 < (subsets secondSeed 12).card := card_pos.mpr
    ⟨witness,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.1,sub.2.1⟩,sub.2.2⟩⟩
  have h := relation_profiles size safe
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at h
  exact ⟨size,safe,ten,by omega⟩

theorem third_type : Green51SixteenMaximal.seed.card=16 ∧ (¬∃p,FlatAt Green51SixteenMaximal.seed p) ∧
    (subsets Green51SixteenMaximal.seed 10).card=4 ∧ (subsets Green51SixteenMaximal.seed 12).card=0 := by
  have c := Green51SixteenMaximal.certificates
  have pos : 0 < (subsets Green51SixteenMaximal.seed 10).card := card_pos.mpr
    ⟨Green51SixteenMaximal.mark,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨c.2.2.1,c.2.2.2.1⟩,c.2.2.2.2⟩⟩
  have h := relation_profiles c.1 Green51SixteenMaximal.avoids
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at h
  exact ⟨c.1,Green51SixteenMaximal.avoids,by omega,by omega⟩

end Green51SixteenCases
#print axioms Green51SixteenCases.first_type
#print axioms Green51SixteenCases.second_type
#print axioms Green51SixteenCases.third_type
