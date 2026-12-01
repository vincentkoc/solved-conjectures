import CunninghamJonesFullQuarticWindow
import CunninghamJonesQuarticResidueSignatures

/-! Two or three shifts in distinct classes modulo fifteen have independent quartic fields at every odd exponent. -/
namespace CunninghamChain.JonesQuarticBanks
open Polynomial Finset JonesCubicShifts
open scoped Classical
noncomputable section

theorem unrestricted_triples (u : ℕ) (A : Finset ℕ) (small : A.card≤3)
    (distinct : Set.InjOn (fun k : ℕ => k%15) (A:Set ℕ)) :
    Function.Bijective (bankAction (fibre u) A) ∧
      Module.finrank ℚ (∏ k∈A,fibre u k).SplittingField=24^A.card := by
  apply full_of_independent_resolvents
  intro B sub ne
  rcases Nat.even_or_odd B.card with ev|od
  · have two : B.card=2 := by have := card_le_card sub;have := card_pos.mpr ne;obtain ⟨h,eq⟩ := ev;omega
    obtain ⟨i,j,diff,eq⟩ := card_eq_two.mp two
    subst B
    have sep : i%15≠j%15 := fun e => diff (distinct (sub (mem_insert_self ..)) (sub (mem_insert_of_mem (mem_singleton_self j))) e)
    rw [prod_insert (by simpa using diff),prod_singleton]
    exact pair_nonsquare u i j sep
  · exact odd_bank_nonsquare u od

theorem three_consecutive (u : ℕ) :
    Function.Bijective (bankAction (fibre u) (range 3)) ∧
      Module.finrank ℚ (∏ k∈range 3,fibre u k).SplittingField=13824 := by
  have h := unrestricted_triples u (range 3) (by simp) (by
    intro i hi j hj eq
    change i%15=j%15 at eq
    have il := mem_range.mp hi
    have jl := mem_range.mp hj
    omega)
  simpa only [card_range,show (24:ℕ)^3=13824 by decide] using h

#print axioms unrestricted_triples
#print axioms three_consecutive
end
end CunninghamChain.JonesQuarticBanks
