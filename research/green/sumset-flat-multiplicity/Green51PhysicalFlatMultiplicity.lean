import Green51FlatAvoidanceCounts
import Green51SumsetFlatReadout

/-! # The exact number of distinct flat carriers in the sampled sumset -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Finset Green53BasisHoles Green51FixedCodimensionFlats
open scoped Classical Pointwise

noncomputable def contained {d : ℕ} (r : ℕ) (A : Finset (Cube d)) :=
  ((flatFamily d r).filter (fun S => S⊆A+A)).card

theorem two_points {d r : ℕ} (room : r< d) {S : Finset (Cube d)} (hs : S∈flatFamily d r) :
    2≤ S.card := by
  obtain ⟨f,onto,v,rfl⟩ := mem_family.mp hs
  rw [onto_size f onto]
  exact (show 2^1≤2^(d-r) by apply Nat.pow_le_pow_right (by decide);omega)

theorem physical_survival {d r : ℕ} (room : r< d) (A S : Finset (Cube d)) (hs : S∈flatFamily d r) :
    Disjoint ((univ.erase 0)∩(A+A)ᶜ) S ↔ S⊆A+A := by
  have size := two_points room hs
  rcases A.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · have no : ¬S⊆{(0:Cube d)} := by
      intro sub
      have c := card_le_card sub
      simp only [card_singleton] at c
      omega
    obtain ⟨s,ins,out⟩ := Finset.not_subset.mp no
    simp only [mem_singleton] at out
    constructor
    · intro h
      exact False.elim (Finset.disjoint_left.mp h (show s∈_ by simp [out]) ins)
    · intro h
      have mem := h ins
      simpa using mem
  · have zero : (0:Cube d)∈A+A := ZModModule.add_self a ▸ add_mem_add ha ha
    constructor
    · intro h x hx
      by_contra miss
      have ne : x≠0 := by rintro rfl;exact miss zero
      exact Finset.disjoint_left.mp h (mem_inter.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,mem_compl.mpr miss⟩) hx
    · intro h
      exact Finset.disjoint_left.mpr fun x hx hs => (mem_compl.mp (mem_inter.mp hx).2) (h hs)

theorem contained_eq {d r : ℕ} (room : r< d) (A : Finset (Cube d)) :
    contained r A=tally r ((univ.erase 0)∩(A+A)ᶜ) := by
  apply congrArg Finset.card
  ext S
  simp only [survivors,mem_filter]
  exact and_congr_right fun hs => (physical_survival room A S hs).symm

theorem positive_iff {d r : ℕ} (D : Finset (Cube d)) : 0< tally r D ↔ avoidsFlat r D := by
  change 0<(survivors r D).card ↔ _
  rw [card_pos]
  constructor
  · rintro ⟨S,hS⟩
    obtain ⟨f,hf,v,rfl⟩ := mem_family.mp (mem_filter.mp hS).1
    exact ⟨f,hf,v,fun x hx eqn => Finset.disjoint_left.mp (mem_filter.mp hS).2 hx (mem_filter.mpr ⟨mem_univ _,eqn⟩)⟩
  · rintro ⟨f,hf,v,avoid⟩
    exact ⟨fibre f v,mem_filter.mpr ⟨mem_family.mpr ⟨f,hf,v,rfl⟩,Finset.disjoint_left.mpr fun x hx hy =>
      avoid x hx (mem_filter.mp hy).2⟩⟩

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.two_points
#print axioms Green51FlatMultiplicityLaw.physical_survival
#print axioms Green51FlatMultiplicityLaw.contained_eq
#print axioms Green51FlatMultiplicityLaw.positive_iff
