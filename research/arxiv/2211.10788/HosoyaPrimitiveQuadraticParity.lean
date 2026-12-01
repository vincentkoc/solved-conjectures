import HosoyaCompleteTargetFibres
import HosoyaInertDyadicTorus

/-! The first two coindex tests are the quadratic characters of minus one and eleven. -/
namespace Arxiv.«2211.10788».SimultaneousPrimitive
open DicksonDivisors HosoyaCoindexFibres JointCoindexLaw
noncomputable section

theorem group_even {p : ℕ} [hp : Fact p.Prime] (large : 11<p) : 2∣groupSize p := by
  obtain ⟨j,h⟩ := hp.out.odd_of_ne_two (by omega)
  unfold groupSize
  split <;> omega

theorem card_positive {F : Type*} [Fintype F] (P : F → Prop) : 0<Nat.card {x : F // P x} ↔ ∃ x,P x := by
  classical
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨x,h⟩⟩,_⟩; exact ⟨x,h⟩
  · rintro ⟨x,h⟩; exact ⟨⟨⟨x,h⟩⟩,inferInstance⟩

theorem source_even {p : ℕ} [Fact p.Prime] (large : 11<p) :
    2∣coindex p ↔ IsSquare (-1:ZMod p) := by
  have id := source_card large 2
  rw [Nat.gcd_eq_right (group_even large)] at id
  have test : 2∣coindex p ↔ 0<Nat.card {x : ZMod p // D 2 x= -3} := by
    rw [id]; split <;> simp_all
  rw [test,card_positive]
  have two (x : ZMod p) : D 2 x=x^2-2 := by simp [D];ring
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x,?_⟩
    rw [two] at h
    linear_combination -h
  · rintro ⟨x,h⟩
    refine ⟨x,?_⟩
    rw [two]
    linear_combination -h

theorem target_even {p : ℕ} [Fact p.Prime] (large : 11<p) :
    2∣targetIndex p ↔ IsSquare (11:ZMod p) := by
  have nz : (11:ZMod p)≠0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 11 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) large)
  have id := target_fibre_card large 2
  rw [Nat.gcd_eq_right (group_even large)] at id
  have test : 2∣targetIndex p ↔ 0<Nat.card {x : ZMod p // D 2 x=27/11} := by
    rw [id]; split <;> simp_all
  rw [test,card_positive,←OddHosoyaAction.Inert.target_two large]
  exact exists_congr (fun x => (eq_div_iff nz).trans (by rw [mul_comm]))

theorem minus_eleven_square {p : ℕ} [Fact p.Prime] (large : 11<p) :
    IsSquare (-11:ZMod p) ↔ (IsSquare (-1:ZMod p) ↔ IsSquare (11:ZMod p)) := by
  have nz : (11:ZMod p)≠0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 11 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) large)
  have m : (-1:ZMod p)≠0 := neg_ne_zero.mpr one_ne_zero
  have v : (-11:ZMod p)=(-1)*11 := by ring
  rw [←quadraticChar_one_iff_isSquare (neg_ne_zero.mpr nz),v,map_mul]
  by_cases a : IsSquare (-1:ZMod p) <;> by_cases b : IsSquare (11:ZMod p)
  all_goals first | rw [(quadraticChar_one_iff_isSquare m).mpr a] | rw [quadraticChar_neg_one_iff_not_isSquare.mpr a]
  all_goals first | rw [(quadraticChar_one_iff_isSquare nz).mpr b] | rw [quadraticChar_neg_one_iff_not_isSquare.mpr b]
  all_goals norm_num [a,b]

#print axioms source_even
#print axioms target_even
#print axioms minus_eleven_square
end
end Arxiv.«2211.10788».SimultaneousPrimitive
