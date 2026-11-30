import HosoyaCoindexSourceTests
import HosoyaInertDyadicTorus
import HosoyaInertCoprimePreimages

/-! At twice an odd level the extra tests are quadratic characters. -/
namespace Arxiv.«2211.10788».HosoyaCoindexFibres
open DicksonDivisors PrimaryObstructions HosoyaGlobalRank OddHosoyaAction
open scoped Classical
noncomputable section

theorem rank_two_iff {p : ℕ} [hp : Fact p.Prime] (large : 11<p) :
    rankTest 2 p ↔ IsSquare (-1:ZMod p) := by
  have two : 2 ∣ groupSize p := by
    have h := hp.out.eq_two_or_odd
    unfold groupSize
    split <;> omega
  have card := source_card large 2
  rw [Nat.gcd_eq_right two] at card
  have positive : 0 < Nat.card {x : ZMod p // D 2 x=(-3)} ↔ IsSquare (-1:ZMod p) := by
    rw [Nat.card_pos_iff]
    have eval (x : ZMod p) : D 2 x=x^2-2 := by simp [D];ring
    constructor
    · rintro ⟨⟨⟨x,h⟩⟩,_⟩;refine ⟨x,?_⟩;rw [eval] at h;linear_combination -h
    · rintro ⟨x,h⟩;refine ⟨⟨⟨x,?_⟩⟩,inferInstance⟩;rw [eval];linear_combination -h
  rw [←coindex_factor_iff large,←positive,card]
  split <;> simp_all

theorem double_target {p m : ℕ} [hp : Fact p.Prime] (large : 11<p) (odd : Odd m) :
    (∃ y : ZMod p,11*D (2*m) y=27) ↔
      IsSquare (11:ZMod p) ∧ ∃ y : ZMod p,11*D m y=27 := by
  have ne (r : ℕ) (hr : 0<r) (sm : r<p) : (r:ZMod p)≠0 :=
    (ZMod.natCast_eq_zero_iff ..).not.mpr (Nat.not_dvd_of_pos_of_lt hr sm)
  have e11 : (11:ZMod p)≠0 := by exact_mod_cast ne 11 (by decide) large
  let t : ZMod p := 27/11
  have scale {k : ℕ} : (∃ y : ZMod p,11*D k y=27) ↔ ∃ y : ZMod p,D k y=t := by
    apply exists_congr
    intro y
    dsimp [t]
    rw [eq_div_iff e11,mul_comm]
  rw [←Inert.target_two large,scale,scale,scale]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨⟨D m x,by rwa [←compose]⟩,⟨D 2 x,by rwa [←compose,Nat.mul_comm m 2]⟩⟩
  · rintro ⟨a,b⟩
    have p5 : (5:ZMod p)≠0 := by exact_mod_cast ne 5 (by decide) (by omega)
    have p7 : (7:ZMod p)≠0 := by exact_mod_cast ne 7 (by decide) (by omega)
    have reg : t≠2 := by intro h;apply p5;dsimp [t] at h;field_simp at h;linear_combination h
    have neg : t≠ -2 := by
      intro h;apply pow_ne_zero 2 p7;dsimp [t] at h;field_simp at h;linear_combination h
    exact coprime_preimages (Nat.coprime_two_left.mpr odd) reg neg a b

theorem double_event {p m : ℕ} [hp : Fact p.Prime] (large : 11<p) (odd : Odd m) (joint : Bool) :
    coindexEvent (2*m) joint p ↔ coindexEvent m joint p ∧ IsSquare (-1:ZMod p) ∧
      (joint=true → IsSquare (11:ZMod p)) := by
  have rank : rankTest (2*m) p ↔ rankTest 2 p ∧ rankTest m p := by
    simp only [←coindex_factor_iff large]
    exact ⟨fun h => ⟨(dvd_mul_right 2 m).trans h,(dvd_mul_left m 2).trans h⟩,
      fun h => (Nat.coprime_two_left.mpr odd).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [coindexEvent,large,true_and,rank,rank_two_iff large,double_target large odd]
  tauto

#print axioms rank_two_iff
#print axioms double_target
#print axioms double_event
end
end Arxiv.«2211.10788».HosoyaCoindexFibres
