import RefactorableReciprocalCharge

/-! Summing the residual harmonic weights over the coprime core and the surplus valuation. -/
namespace RefactorableNumber.SquareRootCount
open Finset

theorem residual_harmonic {z : ℝ} (hz : 0 < z) (small : z ≤ 1) (bal : z^2=(3:ℝ)⁻¹) (Y : ℕ) :
    (∑ m ∈ Ioc 0 Y,residualWeight m/m) ≤
      (2/z)*∑ b ∈ Ioc 0 Y,factorWeight z b/b := by
  classical
  let S := (Ioc 0 Y).filter residual
  let T := (Ioc 0 Y) ×ˢ (range (Y+1))
  let key (m : ℕ) := (core m,surplus m)
  let W (p : ℕ × ℕ) := z⁻¹*(factorWeight z p.1/p.1)*((3:ℝ)⁻¹)^p.2
  have prop {m : ℕ} (hm : m∈S) : (0 < m ∧ m ≤ Y) ∧ residual m :=
    ⟨mem_Ioc.mp (mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
  have inj : Set.InjOn key S := by
    intro a ha b hb eq
    have e : core a=core b := congrArg Prod.fst eq
    have s : surplus a=surplus b := congrArg Prod.snd eq
    rw [← reconstruct (prop ha).1.1 (prop ha).2,← reconstruct (prop hb).1.1 (prop hb).2]
    rw [e,s]
  have sub : S.image key ⊆ T := by
    intro _ h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    have h := prop hm
    have lo : 0 < core m := Nat.ordCompl_pos 3 h.1.1.ne'
    have hi : core m ≤ Y := (Nat.ordCompl_le m 3).trans h.1.2
    have v := Nat.factorization_lt 3 h.1.1.ne'
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,mem_range.mpr (by dsimp [key,surplus]; omega)⟩
  have series : ∑ i ∈ range (Y+1),((3:ℝ)⁻¹)^i ≤ 2 := by
    have h := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (3:ℝ)⁻¹) (by norm_num)).sum_le_tsum
      (range (Y+1)) (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
    norm_num at h ⊢
    linarith
  calc
    _ = ∑ m ∈ S,1/(m:ℝ) := by
      rw [show S=(Ioc 0 Y).filter residual from rfl,sum_filter]
      apply sum_congr rfl
      intro m hm
      have pos := (mem_Ioc.mp hm).1
      by_cases g : residual m <;> simp [residualWeight,g,pos.ne']
    _ ≤ ∑ m ∈ S,W (key m) := sum_le_sum fun m hm =>
      reciprocal_charge (prop hm).1.1 (prop hm).2 hz small bal
    _ = ∑ p ∈ S.image key,W p := (sum_image (by exact inj)).symm
    _ ≤ ∑ p ∈ T,W p := sum_le_sum_of_subset_of_nonneg sub (fun p _ _ =>
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hz.le) (div_nonneg (weight_nonneg hz.le _) (Nat.cast_nonneg _))) (by positivity))
    _ ≤ _ := by
      rw [show T=(Ioc 0 Y) ×ˢ (range (Y+1)) from rfl,sum_product,mul_sum]
      apply sum_le_sum
      intro b _
      dsimp [W]
      rw [← mul_sum]
      calc
        _ ≤ (z⁻¹*(factorWeight z b/b))*2 := mul_le_mul_of_nonneg_left series
          (mul_nonneg (inv_nonneg.mpr hz.le) (div_nonneg (weight_nonneg hz.le _) (Nat.cast_nonneg _)))
        _ = _ := by ring

#print axioms RefactorableNumber.SquareRootCount.residual_harmonic
end RefactorableNumber.SquareRootCount
