import Green39PeriodicCoverSizes
import Green39PrimeSaturationWindow
import Green39PrimeAffineThreshold

/-! # The original prime event measures order zero, and the terminal prime value is p -/

open Finset Real Green39ListExpansionMinimum Green39TerminalStationaryMinimum Green39PeriodicCoverSizes
open Green39PrimeAffineThreshold Green39IndependentSliceProbability Green39SliceExtensions
open scoped Classical Pointwise

namespace Green39TerminalSourceScope

theorem ordinary {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {k m : ℕ} (ne : A.Nonempty) (fit : k≤Fintype.card G) :
    minimum k 0 A ≤ m ↔ ∃ T : Finset G,T.card ≤ m ∧ A+T=univ := by
  constructor
  · intro low
    obtain ⟨T,Ss,full,len,_,card⟩ := Green39ListExpansionMinimum.witness (h:=0) ne fit
    have eq : Ss=[] := List.length_eq_zero_iff.mp len
    exact ⟨T,(by simpa [eq] using card : T.card ≤ minimum k 0 A).trans low,full⟩
  · rintro ⟨T,cap,full⟩
    exact le_of_feasible ⟨T,[],full,rfl,by simp,by simpa using cap⟩

theorem source_cost {p k m : ℕ} [NeZero p] (kp : 0<k) (fit : k≤p) :
    (Green39.proportionCoverable p k m:ℝ)=chance (fun A : Finset (ZMod p) => minimum k 0 A ≤ m) k := by
  rw [source_proportion fit]
  have same : good (fun A : Finset (ZMod p) => ∃ T : Finset (ZMod p),T.card ≤ m ∧ A+T=univ) k =
      good (fun A : Finset (ZMod p) => minimum k 0 A ≤ m) k := by
    ext A
    simp only [mem_good]
    constructor
    · rintro ⟨card,yes⟩
      exact ⟨card,(ordinary (card_pos.mp (card ▸ kp)) (by simpa using fit)).mpr yes⟩
    · rintro ⟨card,yes⟩
      exact ⟨card,(ordinary (card_pos.mp (card ▸ kp)) (by simpa using fit)).mp yes⟩
  unfold chance
  rw [same]

theorem prime_terminal {p k : ℕ} [NeZero p] (prime : p.Prime) (two : 2≤k) (fit : k≤p)
    {A : Finset (ZMod p)} (ne : A.Nonempty) : terminal k A=p := by
  have actual := Green39PrimeSaturationWindow.eventually_full prime two fit ne
  have low := minimum_le (r:=p) ne (by simpa using fit)
  rw [actual] at low
  have high := (terminal_eligible ne (by simpa using fit)).1
  exact le_antisymm (by simpa using high) low

#print axioms ordinary
#print axioms source_cost
#print axioms prime_terminal

end Green39TerminalSourceScope
