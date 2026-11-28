import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The local distribution of a summand of an ordered unit triple at a prime. -/
namespace Arxiv.«2501.03234».ThetaTernaryLocalLaw
open Finset
variable (q : ℕ) [Fact q.Prime]
noncomputable section

def choices (u a : ZMod q) := (univ : Finset (ZMod q)).filter (fun v => v≠0 ∧ u-a-v≠0)

theorem choices_eq (u a : ZMod q) :
    choices q u a=(univ.erase 0).erase (u-a) := by
  ext v
  simp only [choices,mem_filter,mem_erase,mem_univ,true_and,and_true,sub_ne_zero]
  tauto

theorem local_count (u a : ZMod q) :
    ((choices q u a).card:ℂ) = (q:ℂ)-2+if a=u then 1 else 0 := by
  have hq : 2≤q := (Fact.out : Nat.Prime q).two_le
  rw [choices_eq]
  by_cases h : a=u
  · subst a
    simp only [sub_self,erase_idem,card_erase_of_mem (mem_univ (0:ZMod q)),card_univ,
      ZMod.card,ite_true,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
    ring
  · have hs : u-a∈(univ.erase 0 : Finset (ZMod q)) := by simp [sub_ne_zero,Ne.symm h]
    rw [card_erase_of_mem hs,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,if_neg h]
    push_cast [Nat.cast_sub (by omega : 1≤q-1),Nat.cast_sub (by omega : 1≤q)]
    ring

/-- Summing over the second coordinate, the third is uniquely u-a-v. -/
def weighted (u : ZMod q) (f : ZMod q → ℂ) : ℂ :=
  ∑ a∈univ.erase 0,f a*(choices q u a).card

theorem weighted_eq (u : ZMod q) (f : ZMod q → ℂ) :
    weighted q u f = (q-2:ℂ)*(∑ a∈univ.erase 0,f a)+(if u=0 then 0 else f u) := by
  classical
  simp only [weighted,local_count,mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    ring
  · by_cases h : u=0 <;> simp [h]

theorem total (u : ZMod q) :
    weighted q u (fun _ => 1) = (q-1:ℂ)*(q-2)+(if u=0 then 0 else 1) := by
  have hq : 1≤q := (Fact.out : Nat.Prime q).one_lt.le
  rw [weighted_eq]
  simp only [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,
    Nat.cast_sub hq,Nat.cast_one]
  ring

/-- The numerator for a nonprincipal multiplicative character is exactly χ(u).
Thus the unit-target attenuation is 1/(q²-3q+3), and at a zero target it vanishes. -/
theorem character (u : ZMod q) (χ : DirichletCharacter ℂ q) (hχ : χ≠1) :
    weighted q u χ = χ u := by
  have hz : χ 0=0 := χ.map_zero
  have hsum : ∑ a∈univ.erase (0:ZMod q),χ a=0 := by
    have h := sum_erase_add (s:=univ) (fun a => χ a) (mem_univ (0:ZMod q))
    rw [hz,add_zero,MulChar.sum_eq_zero_of_ne_one hχ] at h
    exact h
  rw [weighted_eq,hsum,mul_zero,zero_add]
  split_ifs with h
  · simp [h,hz]
  · rfl

theorem character_mean {u : ZMod q} (hu : u≠0) (χ : DirichletCharacter ℂ q) (hχ : χ≠1) :
    weighted q u χ / weighted q u (fun _ => 1) = χ u / ((q:ℂ)^2-3*q+3) := by
  rw [character q u χ hχ,total,if_neg hu]
  ring

#print axioms local_count
#print axioms character
#print axioms character_mean
end
end Arxiv.«2501.03234».ThetaTernaryLocalLaw
