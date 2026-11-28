import ThetaHorizontalCollisions
import ThetaReciprocalFibers

/-! The additive fourth moment of a varying-denominator reciprocal phase table. -/
namespace Arxiv.«2501.03234».ThetaHorizontalFourthMoment
open Finset ThetaHorizontalCollisions
noncomputable section
variable {L : ℕ} [NeZero L]

def wave (s : Finset ℕ) (j : ℕ) (t : ZMod L) : ℂ :=
  ∑ d∈s,ZMod.stdAddChar ((freq L j d:ZMod L)*t)

def count (s : Finset ℕ) (j : ℕ) (z : ZMod L) :=
  ((s ×ˢ s).filter fun v => (total L j v:ZMod L)=z).card

theorem count_eq (s : Finset ℕ) (j : ℕ) (z : ZMod L) : count s j z=(cyclic s L j z.val).card := by
  unfold count cyclic
  congr 1
  ext v
  simp only [mem_filter]
  have h : (total L j v:ZMod L)=z ↔ total L j v%L=z.val := by
    rw [←(ZMod.val_injective L).eq_iff,ZMod.val_natCast]
  rw [h]

theorem mass (s : Finset ℕ) (j : ℕ) : (∑ z : ZMod L,count s j z)=s.card^2 := by
  rw [pow_two,←card_product]
  exact (card_eq_sum_card_fiberwise (s:=s ×ˢ s) (t:=univ) (f:=fun v => (total L j v:ZMod L))
    (fun _ _ => mem_univ _)).symm

theorem squared (s : Finset ℕ) (j : ℕ) (t : ZMod L) :
    wave s j t^2=∑ z : ZMod L,(count s j z:ℂ)*ZMod.stdAddChar (z*t) := by
  let f (v : ℕ×ℕ) : ZMod L := total L j v
  have h₁ : wave s j t^2=∑ v∈s ×ˢ s,ZMod.stdAddChar (f v*t) := by
    rw [wave,pow_two,sum_mul,sum_product]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    rw [←AddChar.map_add_eq_mul,←add_mul]
    simp [f,total]
  rw [h₁,←sum_fiberwise_of_maps_to (t:=univ) (g:=f) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro z _
  rw [show (count s j z:ℂ)*ZMod.stdAddChar (z*t)=
      ∑ _v∈(s ×ˢ s).filter (fun v => f v=z),ZMod.stdAddChar (z*t) by simp [count,f]]
  apply sum_congr rfl
  intro v hv
  rw [(mem_filter.mp hv).2]

theorem moment (s : Finset ℕ) (j : ℕ) :
    (∑ t : ZMod L,‖wave s j t‖^4)=(L:ℝ)*∑ z : ZMod L,(count s j z:ℝ)^2 := by
  have H := ThetaReciprocalFibers.integer_parseval (q:=L) (fun z => (count s j z:ℤ))
  simp only [Int.cast_natCast] at H
  simp_rw [←squared,norm_pow,←pow_mul] at H
  exact H

theorem bound {s : Finset ℕ} {j B : ℕ} (h : ∀ z : ZMod L,count s j z≤B) :
    (∑ t : ZMod L,‖wave s j t‖^4)≤L*(s.card:ℝ)^2*B := by
  rw [moment,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [←Nat.cast_pow,←mass (L:=L) s j,Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro z _
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h z) (Nat.cast_nonneg _)

#print axioms moment
#print axioms bound
end
end Arxiv.«2501.03234».ThetaHorizontalFourthMoment
