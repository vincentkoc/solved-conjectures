import Green51MarkedIncidenceBalance
import Green51ElevenExtensionSums

/-! # Count the four-point planes by their three-point subsets -/

open Finset Green50Downsets Green51TenDimensions Green51PerfectColumns
open Green51OrbitPopulations
open scoped Classical
namespace Green51Saturation
local notation "V" => Cube 11

theorem sum_ne_two (A : Finset V) (h : A.card=2) : syndrome A≠0 := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp h
  unfold syndrome;rw [sum_pair ne]
  intro eq;exact ne (add_left_cancel ((ZModModule.add_self x).trans eq.symm))

theorem triple_new (A : Finset V) (size : A.card=3) : syndrome A∉A := by
  intro hx
  have eq := A.add_sum_erase id hx
  change syndrome A+syndrome (A.erase (syndrome A))=syndrome A at eq
  apply sum_ne_two (A.erase (syndrome A)) (by rw [card_erase_of_mem hx,size])
  exact add_left_cancel (eq.trans (add_zero _).symm)

noncomputable def planes : Finset (Finset V) := univ.filter (fun A => A.card=4 ∧ syndrome A=0)

theorem planes_card : planes.card=357389824 := by
  let triples := (univ : Finset V).powersetCard 3
  have up (A) (h : A∈triples) : upwards A planes={syndrome A} := by
    have n := (mem_powersetCard.mp h).2
    ext x
    constructor
    · intro hx
      obtain ⟨fresh,good⟩ := (mem_filter.mp hx).2
      have z := (mem_filter.mp good).2.2
      change (∑y∈insert x A,y)=0 at z
      rw [sum_insert fresh] at z
      exact mem_singleton.mpr (add_right_cancel (z.trans (ZModModule.add_self (syndrome A)).symm))
    · rintro hx
      obtain rfl := mem_singleton.mp hx
      have fresh := triple_new A n
      refine mem_filter.mpr ⟨mem_univ _,fresh,mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
      · rw [card_insert_of_notMem fresh,n]
      · unfold syndrome at *;rw [sum_insert fresh];exact ZModModule.add_self _
  have down (B) (h : B∈planes) : downwards B triples=B := by
    apply filter_true_of_mem;intro x hx
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_erase_of_mem hx,(mem_filter.mp h).2.1]⟩
  have eq := incidence_uniform triples planes 1 4
    (fun A ha => by rw [up A ha,card_singleton])
    (fun B hb => by rw [down B hb,(mem_filter.mp hb).2.1])
  have c : triples.card=(2048:ℕ).choose 3 := by
    change ((univ : Finset V).powersetCard 3).card=_
    rw [card_powersetCard,card_univ,show Fintype.card V=2048 by norm_num [Cube]]
  rw [c] at eq
  have fixed : (2048:ℕ).choose 3=1429559296 := by decide +kernel
  omega

end Green51Saturation
#print axioms Green51Saturation.planes_card
