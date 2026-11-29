import ThetaEndpointLargeWave

/-! Total horizontal signal over the short multiplier range. -/
namespace Arxiv.«2501.03234».ThetaEndpointFirstMoment
open Finset Complex Real ThetaAdditiveReciprocity ThetaHorizontalTable ThetaHorizontalPositiveKernel
open ThetaAlignedKernelMass ThetaShortDivisorEuler ThetaPrimorialPrimeRows
noncomputable section

def total (p N M : ℕ) : ℝ := ∑ j∈Ico 1 M,‖horizontal p N (j:ℤ)‖

theorem bound (p N M : ℕ) : (∑ d∈range N,‖packet p d M‖^2) ≤
    (M:ℝ)*N+2*M*total p N M := by
  let F (j : ℕ) := ‖horizontal p N (j:ℤ)‖
  rw [expand]
  have rows (i : ℕ) (hi : i∈range M) : (∑ l∈range M,(horizontal p N ((i:ℤ)-l)).re)≤
      (N:ℝ)+2*total p N M := by
    let s := (range M).erase i
    let f (l : ℕ) := (((i:ℤ)-l).natAbs,decide (i < l))
    have hinj : Set.InjOn f s := by
      intro l hl q hq he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      change ((i:ℤ)-l).natAbs=((i:ℤ)-q).natAbs at h₁
      change decide (i < l)=decide (i < q) at h₂
      by_cases h : i < l
      · have h' : i < q := of_decide_eq_true (h₂ ▸ decide_eq_true h)
        rw [Int.natAbs_natCast_sub_natCast_of_le h.le,Int.natAbs_natCast_sub_natCast_of_le h'.le] at h₁
        omega
      · have h' : ¬i < q := by simpa [h] using h₂.symm
        rw [Int.natAbs_natCast_sub_natCast_of_ge (by omega),Int.natAbs_natCast_sub_natCast_of_ge (by omega)] at h₁
        omega
    have hm : s.image f⊆(Ico 1 M) ×ˢ (univ:Finset Bool) := by
      intro w hw
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hw
      obtain ⟨hne,hl⟩ := mem_erase.mp hl
      refine mem_product.mpr ⟨mem_Ico.mpr ⟨Int.natAbs_pos.mpr (by omega),?_⟩,mem_univ _⟩
      rw [←Int.ofNat_lt,Int.natCast_natAbs,abs_lt]
      have := mem_range.mp hi;have := mem_range.mp hl;omega
    have h₁ : (∑ l∈s,(horizontal p N ((i:ℤ)-l)).re)≤2*total p N M := by
      calc
        _ ≤ ∑ l∈s,F (f l).1 := sum_le_sum fun l hl => (Complex.re_le_norm _).trans_eq
          (ThetaHorizontalTable.norm_natAbs p N ((i:ℤ)-l)).symm
        _ = ∑ w∈s.image f,F w.1 := by rw [sum_image hinj]
        _ ≤ ∑ w∈(Ico 1 M) ×ˢ (univ:Finset Bool),F w.1 := sum_le_sum_of_subset_of_nonneg hm (by intros;apply norm_nonneg)
        _ = _ := by simp [sum_product,total,F,mul_sum]
    rw [←sum_erase_add _ _ hi]
    have diag : (horizontal p N ((i:ℤ)-i)).re=(N:ℝ) := by simp [horizontal,row]
    rw [diag]
    dsimp only [s] at h₁
    linarith only [h₁]
  apply (sum_le_sum rows).trans_eq
  simp;ring

theorem lower {p n D A : ℕ} (hD : 0 < D) (hclass : p ≡ 1 [MOD modulus n (D^2)])
    (hA : 16 ≤ A) (hc : A*D≤(divisorsTo n (D^2)).card) :
    (A:ℝ)*D^2/16 ≤ total p (D^2) D := by
  have H := (mass (M:=D) hclass).trans (bound p (D^2) D)
  have hc' : (A:ℝ)*D≤(good n (D^2) D).card+4*(D:ℝ) := by exact_mod_cast hc.trans (many n (D^2) D)
  have ha : (16:ℝ) ≤ A := by exact_mod_cast hA
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  push_cast at H
  apply le_of_mul_le_mul_right (a:=(D:ℝ)) _ hd
  nlinarith only [H,mul_le_mul_of_nonneg_right hc' (sq_nonneg (D:ℝ)),
    mul_le_mul_of_nonneg_right ha (pow_pos hd 3).le]

#print axioms bound
#print axioms lower
end
end Arxiv.«2501.03234».ThetaEndpointFirstMoment
