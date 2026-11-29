import CunninghamLiftingWeightTail

/-! The constant in the factorial comparison and its explicit tail. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset Filter Real
open scoped Topology Classical
noncomputable section

def liftSum (r : ℕ) : ℝ := ∑ p ∈ r.primesLE,liftWeight p*log p

theorem liftSum_mono : Monotone liftSum := by
  intro a b ab
  exact sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono ab) (fun p _ _ => liftWeight_log_nonneg p)

private theorem potential_sum {r b : ℕ} (rb : r ≤ b) :
    ∑ p∈Ioc r b, (tailPotential ((p:ℝ)-1)-tailPotential p) =
      tailPotential r-tailPotential b := by
  induction b, rb using Nat.le_induction with
  | base => simp
  | succ b rb ih =>
    rw [sum_Ioc_succ_top rb,ih]
    simp only [Nat.cast_add_one,add_sub_cancel_right]
    ring

theorem liftSum_remainder {r b : ℕ} (hr : 2 ≤ r) (rb : r ≤ b) :
    liftSum b-liftSum r ≤ 4*(tailPotential r-tailPotential b) := by
  let S := b.primesLE \ r.primesLE
  have hS : S ⊆ Ioc r b := by
    intro p hp
    obtain ⟨hb,notmem⟩ := mem_sdiff.mp hp
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hb
    exact mem_Ioc.mpr ⟨lt_of_not_ge (fun pr => notmem (Nat.mem_primesLE.mpr ⟨pr,prime⟩)),le⟩
  have lhs : liftSum b-liftSum r=∑ p∈S,liftWeight p*log p := by
    simpa [liftSum,S] using (eq_sub_of_add_eq (sum_sdiff (f:=fun p : ℕ => liftWeight p*log p)
      (Nat.primesLE_mono rb))).symm
  rw [lhs]
  calc
    _ ≤ ∑ p∈Ioc r b,liftWeight p*log p :=
      sum_le_sum_of_subset_of_nonneg hS (fun p _ _ => liftWeight_log_nonneg p)
    _ ≤ ∑ p∈Ioc r b,4*(tailPotential ((p:ℝ)-1)-tailPotential p) :=
      sum_le_sum (fun p hp => liftWeight_step (by have := (mem_Ioc.mp hp).1;omega))
    _ = _ := by rw [←mul_sum,potential_sum rb]

private theorem potential_nonneg (r : ℕ) : 0 ≤ tailPotential r :=
  div_nonneg (by have := Real.log_natCast_nonneg r;linarith) (Nat.cast_nonneg _)

def liftingConstant : ℝ := ⨆ r,liftSum r

private theorem sum_bounded : BddAbove (Set.range liftSum) := by
  refine ⟨liftSum 2+4*tailPotential (2:ℕ),?_⟩
  rintro _ ⟨b,rfl⟩
  rcases le_total 2 b with big|small
  · have := liftSum_remainder (le_refl 2) big
    have := potential_nonneg b
    linarith
  · have := liftSum_mono small
    have := potential_nonneg 2
    linarith

theorem liftingConstant_spec : Tendsto liftSum atTop (𝓝 liftingConstant) :=
  tendsto_atTop_ciSup liftSum_mono sum_bounded

theorem liftingConstant_error {r : ℕ} (hr : 2 ≤ r) :
    0 ≤ liftingConstant-liftSum r ∧ liftingConstant-liftSum r ≤ 4*tailPotential r := by
  refine ⟨sub_nonneg.mpr (le_ciSup sum_bounded r),sub_le_iff_le_add.mpr ?_⟩
  apply ciSup_le
  intro b
  rcases le_total r b with big|small
  · have := liftSum_remainder hr big
    have := potential_nonneg b
    linarith
  · have := liftSum_mono small
    have := potential_nonneg r
    linarith

theorem liftingConstant_lower : log 3/4 ≤ liftingConstant := by
  have three : liftedAt 3 := by
    refine ⟨⟨by decide,?_⟩,?_⟩
    · change orderOf (2:ZMod 3)=2
      exact orderOf_eq_prime (by decide) (by decide)
    · intro bad
      have h := pow_orderOf_eq_one (2:ZMod (3^2))
      rw [bad] at h
      exact (by decide : (2:ZMod (3^2))^(3-1:ℕ)≠1) h
  have one : liftWeight 3*log (3:ℕ) ≤ liftSum 3 :=
    single_le_sum (f:=fun p : ℕ => liftWeight p*log p) (fun p _ => liftWeight_log_nonneg p)
      (Nat.mem_primesLE.mpr ⟨le_rfl,by decide⟩)
  have v : liftWeight 3=(1/4:ℝ) := by norm_num [liftWeight,three]
  rw [v] at one
  calc
    _ ≤ liftSum 3 := by simpa [div_eq_mul_inv,mul_comm] using one
    _ ≤ _ := le_ciSup sum_bounded 3

#print axioms liftingConstant_lower
#print axioms liftingConstant_spec
#print axioms liftingConstant_error
end
end CunninghamChain.PairedFixedDivisor
