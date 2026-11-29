import Green51ReciprocalAxisSeeds
import Green51SmallerFibreSpectrum

/-! # A linear partner bound for every admissible fibre cardinality -/

open scoped Pointwise

namespace Green51ReciprocalLabels

open Finset Green50Downsets Green51SparseRootExamples Green51PossibleRootFibres
open scoped Classical Pointwise

theorem linear_partners {c d : ℕ} (poss : Allowed c) (far : 40*c≤d) :
    ∃ n, Occurs (Cube n) c d := by
  obtain ⟨r,hr,cap,C,u,cc,z,nz,hole⟩ := cube_examples poss
  let E := GaloisField 2 r
  letI : NeZero r := ⟨hr.ne'⟩
  letI : Fintype E := Fintype.ofFinite _
  have ce : Fintype.card E=2^r := by
    rw [Module.card_eq_pow_finrank (K:=ZMod 2),GaloisField.finrank 2 hr.ne',ZMod.card]
  have ct : 2<c := by rcases poss with rfl|rfl|h <;> omega
  have space := C.card_le_univ
  simp only [Cube,Fintype.card_fun,Fintype.card_fin,ZMod.card] at space
  obtain ⟨m,S,g,sz,all⟩ := reciprocal_support (K:=E) (by omega) (d:=d) (by omega)
  let e := LinearEquiv.ofFinrankEq (R:=ZMod 2) E (Cube r) (by rw [GaloisField.finrank 2 hr.ne']; simp [Cube])
  have comp : CompleteOn S (e ∘ g) := by
    intro w nw v
    obtain ⟨b,rfl⟩ := e.surjective v
    obtain ⟨x,hx,hy,eq⟩ := all w nw b
    exact ⟨x,hx,hy,(e.map_add ..).symm.trans (congrArg e eq)⟩
  have occ := partial_occurs S (e ∘ g) comp z nz hole (by omega) (by omega)
  let W := E×(Cube 2×Cube m)
  let N := Module.finrank (ZMod 2) (W×Cube r)
  let iso := (LinearEquiv.ofFinrankEq (R:=ZMod 2) (W×Cube r) (Cube N) (by simp [Cube,N])).toAddEquiv
  exact ⟨N,cc ▸ sz ▸ occurs_transport iso occ⟩

theorem linear_pair_criterion {c d : ℕ} (far : 40*c≤d) :
    (∃ n, Occurs (Cube n) c d) ↔ c=4 ∨ c=8 ∨ 10≤c := by
  constructor
  · rintro ⟨_,h⟩
    exact (occurs_allowed h).1
  · exact fun h => linear_partners h far

end Green51ReciprocalLabels

#print axioms Green51ReciprocalLabels.linear_partners
#print axioms Green51ReciprocalLabels.linear_pair_criterion
