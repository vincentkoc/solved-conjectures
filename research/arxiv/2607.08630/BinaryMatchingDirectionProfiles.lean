import BinaryAffineSwitches
import BinaryMatchingProfilePolynomial
import Mathlib.Data.Finsupp.Weight

/-! Direction counts at vertices and the complete local classification at four moved vertices. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

open Finset

variable {V : Type*} [AddCommGroup V] [Fintype V]

noncomputable def directionProfile (f g : Pairing V) : V →₀ ℕ :=
  ∑ x ∈ moved f g, Finsupp.single (f.mate x-x) 1

theorem degree_profile (f g : Pairing V) :
    (directionProfile f g).degree = (moved f g).card := by
  classical simp [directionProfile,map_sum,Finsupp.degree_single]

theorem switch_profile (two : ∀ v : V, v+v=0) {a b : V} (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : b ≠ a) (x : V) :
    directionProfile (switchSquare two ha hb x) (translate two ha) = Finsupp.single b 4 := by
  classical
  rw [directionProfile,switch_moved two ha hb hba]
  calc
    _ = ∑ _z ∈ square a b x, Finsupp.single b (1:ℕ) := by
      apply sum_congr rfl
      intro z hz
      simp [switchSquare,hz]
    _ = Finsupp.single b 4 := by
      rw [sum_const,geometric_square_card two ha hb hba]
      ext j
      simp [Finsupp.single_apply]

theorem classified_at_four (two : ∀ v : V, v+v=0) {a : V} (ha : a ≠ 0) (f : Pairing V)
    (hc : (moved f (translate two ha)).card = 4) {x : V} (hx : x ∈ moved f (translate two ha)) :
    ∃ (b : V) (hb : b ≠ 0), b ≠ a ∧ f = switchSquare two ha hb x := by
  classical
  let b := f.mate x - x
  have y : x+b = f.mate x := by dsimp [b]; abel
  have hb : b ≠ 0 := sub_ne_zero.mpr (f.free x)
  have hba : b ≠ a := by
    intro h
    exact mem_moved.mp hx (by rw [←y,h];rfl)
  obtain ⟨cells,edge⟩ := minimal_square hc hx
  change f.mate (x+a) = f.mate x + a at edge
  have y' : f.mate x + a = x+a+b := by rw [←y];abel
  have cells' : moved f (translate two ha) = square a b x := by
    rw [cells]
    change {x,f.mate x,x+a,f.mate x+a} = _
    rw [y',←y]
    ext z
    simp only [square,mem_insert,mem_singleton]
    tauto
  refine ⟨b,hb,hba,Pairing.ext (funext (fun z => ?_))⟩
  by_cases h : z ∈ square a b x
  · change f.mate z = (if z ∈ square a b x then z+b else z+a)
    rw [if_pos h]
    simp only [square,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact y.symm
    · exact edge.trans y'
    · rw [add_twice two,y,f.back]
    · have h' := f.back (x+a)
      rw [edge,y'] at h'
      simpa [add_twice two] using h'
  · have nz : z ∉ moved f (translate two ha) := by rwa [cells']
    have vz : f.mate z = (translate two ha).mate z := by simpa using nz
    simpa [translate,switchSquare,h] using vz

#print axioms Arxiv.«2607.08630».ProfileCounts.degree_profile
#print axioms Arxiv.«2607.08630».ProfileCounts.switch_profile
#print axioms Arxiv.«2607.08630».ProfileCounts.classified_at_four

end Arxiv.«2607.08630».ProfileCounts
