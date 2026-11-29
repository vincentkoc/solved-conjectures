import ThetaFourierBound
import ThetaEvenRowTransfer

/-! Absolute first moment of the terminal Hardy rows at a fixed odd prime. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaAbsoluteHardyRows
open ThetaDiagonal (U rep sign oddReps)
open ThetaFourier ThetaRationalRows ThetaSignedRowRemainder ThetaEvenRowTransfer

variable {p : ℕ} [Fact p.Prime]

private def count (A : Finset (ZMod p)) (a : ZMod p) : ℂ :=
  ∑ b ∈ A, if a*b ∈ A then (1 : ℂ) else 0

private def error (A : Finset (ZMod p)) (a : ZMod p) : ℂ :=
  ∑ t ∈ univ.erase 0, amp A (-t)*amp A (a*t)

private lemma expansion (A : Finset (ZMod p)) (a : ZMod p) :
    (p : ℂ)*count A a = error A a+(A.card : ℂ)^2 := by
  unfold count
  rw [mul_sum]
  simp_rw [← inversion]
  rw [sum_comm]
  have hf (t : ZMod p) : ∑ b ∈ A, amp A (-t)*ZMod.stdAddChar (a*b*t) =
      amp A (-t)*amp A (a*t) := by
    simp only [amp,mul_sum]
    apply sum_congr rfl
    intro b _
    rw [show a*b*t=b*(a*t) by ring]
  simp_rw [hf]
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p))]
  simp [error,amp,pow_two]

private lemma error_mass (A : Finset (ZMod p)) (hA : 0 ∉ A) :
    ∑ a ∈ A, ‖error A a‖ ≤ (mass A)^2 := by
  calc
    _ ≤ ∑ a ∈ A, ∑ t ∈ univ.erase 0, ‖amp A (-t)‖*‖amp A (a*t)‖ := by
      apply sum_le_sum
      intro a _
      exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => norm_mul _ _)
    _ = ∑ t ∈ univ.erase 0, ‖amp A (-t)‖ * ∑ a ∈ A, ‖amp A (a*t)‖ := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ t ∈ univ.erase 0, ‖amp A (-t)‖*mass A := by
      apply sum_le_sum
      intro t ht
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hn := (mem_erase.mp ht).1
      have hi : Set.InjOn (fun a : ZMod p => a*t) A := (mul_left_injective₀ hn).injOn
      rw [← sum_image (f := fun z => ‖amp A z‖) hi]
      apply sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
        exact mem_erase.mpr ⟨mul_ne_zero (fun he => hA (he ▸ ha)) hn,mem_univ _⟩
      · exact fun _ _ _ => norm_nonneg _
    _ = _ := by
      rw [← sum_mul,sq]
      congr 1
      exact sum_nbij' (fun t => -t) (fun t => -t) (by simp) (by simp) (by simp) (by simp) (by simp)

private lemma sum_odds {M : Type*} [AddCommMonoid M] (f : ZMod p → M) :
    ∑ a ∈ oddReps p, f (a : ZMod p) = ∑ a ∈ odds p, f a := by
  apply sum_bij (fun (a : U p) _ => (a : ZMod p))
  · intro a ha; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
  · exact fun _ _ _ _ he => Units.ext he
  · intro b hb
    have ho := (mem_filter.mp hb).2
    have he : b ≠ 0 := by rintro rfl; simp at ho
    exact ⟨Units.mk0 b he,mem_filter.mpr ⟨mem_univ _,ho⟩,rfl⟩
  · intros; rfl

private lemma row_count (hp : p%2=1) (a : U p) :
    (row a : ℂ) = 4*count (odds p) a-2*((odds p).card : ℂ) := by
  unfold row
  rw [ThetaDiagonal.sum_by_sign hp]
  push_cast
  have hf (b : U p) (hb : b ∈ oddReps p) :
      (sign b : ℂ)*sign (a*b)+sign (-b)*sign (a*(-b)) =
      4*(if (a : ZMod p)*(b : ZMod p) ∈ odds p then (1 : ℂ) else 0)-2 := by
    have ho := (mem_filter.mp hb).2
    rw [mul_neg,ThetaDiagonal.sign_neg hp,ThetaDiagonal.sign_neg hp]
    have h₁ : sign b=1 := if_pos ho
    rw [h₁]
    by_cases h : ((a : ZMod p)*(b : ZMod p)).val%2=1 <;> norm_num [sign,rep,odds,h]
  rw [sum_congr rfl hf,sum_odds (fun y : ZMod p => 4*(if (a : ZMod p)*y ∈ odds p then (1 : ℂ) else 0)-2)]
  simp only [count,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring

private lemma individual (hp : p%2=1) (a : U p) :
    |(row a : ℝ)| ≤ 4*‖error (odds p) a‖/(p : ℝ)+1 := by
  let m := p/2
  have hcard : (odds p).card=m := card_odds hp
  have hn : p=2*m+1 := by dsimp [m]; omega
  have hh : (p : ℂ)*row a = 4*error (odds p) a-2*(m : ℂ) := by
    have ex := expansion (odds p) (a : ZMod p)
    rw [hcard] at ex
    rw [row_count hp,hcard]
    have hc : (p : ℂ)=2*(m : ℂ)+1 := by exact_mod_cast hn
    linear_combination 4*ex-2*(m : ℂ)*hc
  have hN := norm_sub_le (4*error (odds p) a) (2*(m : ℂ))
  rw [← hh] at hN
  simp only [norm_mul,Complex.norm_natCast,Complex.norm_ofNat,Complex.norm_intCast] at hN
  have hpos : (0 : ℝ)<p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hc : (p : ℝ)=2*(m : ℝ)+1 := by exact_mod_cast hn
  rw [show 4*‖error (odds p) a‖/(p : ℝ)+1 = (4*‖error (odds p) a‖+p)/p by field_simp]
  rw [le_div_iff₀ hpos]
  linarith only [hN,hc]

theorem terminal {p : ℕ} [Fact p.Prime] (hp : p%2=1) :
    ∑ h ∈ evenRows p, |(S' h p : ℝ)| ≤ (p : ℝ)*(1+4*(harmonic (p/2) : ℝ)^2) := by
  have hpos := (Nat.cast_pos.mpr (Fact.out : p.Prime).pos : (0 : ℝ)<p)
  have hA : (0 : ZMod p) ∉ odds p := by simp [odds]
  have hm := error_mass (odds p) hA
  have hM := pow_le_pow_left₀ (mass_nonneg (odds p)) (mass_odds hp) 2
  have hc : ((odds p).card : ℝ) ≤ p := by rw [card_odds hp]; exact_mod_cast Nat.div_le_self p 2
  have hrow := fun a (ha : a ∈ oddReps p) => congrArg (fun z : ℤ => |(z : ℝ)|) (row_eq_S' hp ha).symm
  calc
    _ = ∑ a ∈ oddReps p, |(S' (p-rep a) p : ℝ)| := (reindex hp _).symm
    _ = ∑ a ∈ oddReps p, |(row a : ℝ)| := sum_congr rfl hrow
    _ ≤ ∑ a ∈ oddReps p, (4*‖error (odds p) a‖/(p : ℝ)+1) := sum_le_sum fun a _ => individual hp a
    _ = (4*(∑ a ∈ odds p, ‖error (odds p) a‖))/(p : ℝ)+(odds p).card := by
      rw [sum_odds (fun a : ZMod p => 4*‖error (odds p) a‖/(p : ℝ)+1)]
      simp only [sum_add_distrib,← sum_div,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ _ := by
      rw [div_add',div_le_iff₀ hpos]
      · nlinarith only [hm,hM,mul_le_mul_of_nonneg_right hc hpos.le]
      · exact hpos.ne'

#print axioms terminal
end Arxiv.«2501.03234».ThetaAbsoluteHardyRows
