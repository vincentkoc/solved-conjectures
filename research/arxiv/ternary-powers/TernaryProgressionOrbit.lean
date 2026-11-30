import FormalConjectures.Arxiv.«2107.12475».CollatzLike
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Digits.Lemmas

/-! The high ternary block on an arithmetic progression of exponents is a permutation.
The lower block is determined by the initial exponent. -/
namespace Arxiv.«2107.12475».DigitFrequency

theorem four_period (t n : ℕ) : 1 ≡ 4^n [MOD 3^(t+1)] ↔ 3^t ∣ n := by
  by_cases hn : n = 0
  · simp [hn,Nat.ModEq]
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have pos : 1 < 4^n := Nat.one_lt_pow hn (by decide)
  have val := padicValNat.pow_sub_pow (p:=3) (x:=4) (y:=1) (by decide) (by decide)
    (by decide) (by decide) hn
  simp only [one_pow,show 4-1=3 by decide,padicValNat_self] at val
  rw [Nat.modEq_iff_dvd' pos.le,padicValNat_dvd_iff_le (by omega),padicValNat_dvd_iff_le hn,val]
  omega

def term (a t u j : ℕ) := 2^(a + 2*(3^t*u)*j)

theorem term_eq (a t u j : ℕ) : term a t u j = 2^a*4^(3^t*u*j) := by
  rw [term,pow_add,show 2*(3^t*u)*j = 2*(3^t*u*j) by ring,pow_mul,show (2:ℕ)^2=4 by decide]

theorem fixed_low (a t u j : ℕ) : 2^a ≡ term a t u j [MOD 3^(t+1)] := by
  rw [term_eq]
  have h := (four_period t (3^t*u*j)).mpr (by simp [Nat.mul_assoc])
  simpa only [mul_one] using h.mul_left (2^a)

theorem progression_injective (a t u m : ℕ) (hu : Nat.Coprime 3 u) :
    Function.Injective (fun j : Fin (3^m) => term a t u j % 3^(t+m+1)) := by
  suffices ordered : ∀ i j : Fin (3^m), i ≤ j →
      term a t u i % 3^(t+m+1) = term a t u j % 3^(t+m+1) → i=j by
    intro i j h
    rcases le_total i j with le|le
    · exact ordered i j le h
    · exact (ordered j i le h.symm).symm
  intro i j le h
  rw [term_eq,term_eq] at h
  have c : Nat.Coprime (3^(t+m+1)) (2^a) := ((by decide : Nat.Coprime 3 2).pow_right a).pow_left _
  have cancel := Nat.ModEq.cancel_left_of_coprime c h
  let d := (j:ℕ)-(i:ℕ)
  have add : (i:ℕ)+d=j := Nat.add_sub_of_le le
  have eq : 4^(3^t*u*(i:ℕ))*1 ≡ 4^(3^t*u*(i:ℕ))*4^(3^t*u*d) [MOD 3^(t+m+1)] := by
    rw [mul_one,←pow_add,←Nat.mul_add,add]
    exact cancel
  have cop : Nat.Coprime (3^(t+m+1)) (4^(3^t*u*(i:ℕ))) :=
    ((by decide : Nat.Coprime 3 4).pow_right _).pow_left _
  have div := (four_period (t+m) _).mp (Nat.ModEq.cancel_left_of_coprime cop eq)
  rw [pow_add,Nat.mul_assoc] at div
  have tiny : 3^m ∣ d := (hu.pow_left m).dvd_of_dvd_mul_left
    ((Nat.mul_dvd_mul_iff_left (by positivity : 0<3^t)).mp div)
  have jm := j.isLt
  have small : d < 3^m := by dsimp only [d]; omega
  by_contra diff
  have ne : (i:ℕ) ≠ j := fun e => diff (Fin.ext e)
  have pos : 0<d := by dsimp only [d]; change (i:ℕ) ≤ j at le; omega
  exact small.not_ge (Nat.le_of_dvd pos tiny)

#print axioms Arxiv.«2107.12475».DigitFrequency.four_period
#print axioms Arxiv.«2107.12475».DigitFrequency.term_eq
#print axioms Arxiv.«2107.12475».DigitFrequency.fixed_low
#print axioms Arxiv.«2107.12475».DigitFrequency.progression_injective
end Arxiv.«2107.12475».DigitFrequency
