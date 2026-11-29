import ThetaFiniteSummandDensity
import ThetaTernaryMarginalProduct
import ThetaTernaryLocalLaw

/-! Exact local densities for arbitrary ternary targets at a prime. -/
namespace Arxiv.«2501.03234».ThetaTernaryPrimeDensity
open Finset ThetaFiniteSummandDensity ThetaTernaryMarginalProduct ThetaTernaryLocalLaw
noncomputable section
private theorem uniq_two : ∀ x : ZMod 2,x≠0 → x=1 := by decide

variable (p : ℕ) [Fact p.Prime]

theorem count : unitCount (ZMod p)=(p:ℝ)-1 := by
  have h₁ := (Fact.out : p.Prime).one_le
  rw [unitCount,←sum_erase_add _ _ (mem_univ (0:ZMod p))]
  have he : ∀ x∈univ.erase (0:ZMod p),unitIndicator (ZMod p) x=1 := fun x hx =>
    if_pos (isUnit_iff_ne_zero.mpr (mem_erase.mp hx).1)
  rw [sum_congr rfl he,show unitIndicator (ZMod p) 0=0 from if_neg not_isUnit_zero,add_zero,
    sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,
    Nat.cast_sub h₁,Nat.cast_one]

theorem binary (t a : ZMod p) : completions (ZMod p) t a=(p:ℝ)-2+if a=t then 1 else 0 := by
  have he : completions (ZMod p) t a=((choices p t a).card:ℝ) := by
    simp only [completions,unitIndicator,isUnit_iff_ne_zero,choices,card_filter]
    push_cast
    apply sum_congr rfl
    intro x _
    split_ifs <;> simp_all
  rw [he]
  have h := congrArg Complex.re (local_count p t a)
  split_ifs at * <;> simpa using h

theorem ternary (t : ZMod p) :
    total (ZMod p) t=((p:ℝ)-1)*(p-2)+(if t=0 then 0 else 1) := by
  have h₁ := (Fact.out : p.Prime).one_le
  have ht : total (ZMod p) t=∑ a∈univ.erase (0:ZMod p),completions (ZMod p) t a := by
    rw [ThetaFiniteSummandDensity.total,←sum_erase_add _ _ (mem_univ (0:ZMod p))]
    simp only [unitIndicator,not_isUnit_zero,ite_false,zero_mul,add_zero]
    apply sum_congr rfl
    intro a ha
    simp only [isUnit_iff_ne_zero,if_pos (mem_erase.mp ha).1,one_mul]
  rw [ht]
  simp only [binary,sum_add_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,ZMod.card,Nat.cast_sub h₁,Nat.cast_one,sum_ite_eq',mem_erase,mem_univ,and_true]
  split_ifs <;> simp_all

theorem prime (t a : ZMod p) (ha : IsUnit a) (ht : p=2 → t≠0) :
    lowerWeight p≤density (ZMod p) t a := by
  have hprime := (Fact.out : p.Prime)
  have hane := isUnit_iff_ne_zero.mp ha
  rw [density,count,binary,ternary,lowerWeight]
  by_cases h₂ : p=2
  · subst p
    have h := ht rfl
    have ha' := uniq_two a hane
    have ht' := uniq_two t h
    norm_num [ha',ht']
  · have h₃ : (3:ℝ)≤p := by exact_mod_cast (show 3≤p by have h := hprime.two_le;omega)
    have hprod := mul_pos (show (0:ℝ)<p-1 by linarith) (show (0:ℝ)<p-2 by linarith)
    have hden : 0<(p:ℝ)^2-3*p+3 := by nlinarith only [hprod]
    rw [if_neg h₂]
    by_cases hzero : t=0
    · rw [if_pos hzero,if_neg (by simpa only [hzero] using hane),add_zero,add_zero,div_self hprod.ne']
      linarith only [one_div_pos.mpr hden]
    · rw [if_neg hzero,show ((p:ℝ)-1)*(p-2)+1=p^2-3*p+3 by ring,le_div_iff₀ hden]
      have h : (1-1/((p:ℝ)^2-3*p+3))*(p^2-3*p+3)=((p:ℝ)-1)*(p-2) := by
        rw [sub_mul,one_mul,one_div,inv_mul_cancel₀ hden.ne']
        ring
      rw [h]
      split_ifs <;> nlinarith only [h₃]

#print axioms count
#print axioms binary
#print axioms ternary
#print axioms prime
end
end Arxiv.«2501.03234».ThetaTernaryPrimeDensity
