import ThetaEndpointLargeWave

/-! Count short multipliers exceeding the square-root endpoint threshold. -/
namespace Arxiv.«2501.03234».ThetaEndpointFrequencyCount
open Finset Complex Real ThetaAdditiveReciprocity ThetaHorizontalTable ThetaHorizontalPositiveKernel
open ThetaAlignedKernelMass ThetaShortDivisorEuler ThetaPrimorialPrimeRows
noncomputable section
open scoped Classical

def large (p N M : ℕ) (T : ℝ) : Finset ℕ := (Ico 1 M).filter (fun j => T<‖horizontal p N (j:ℤ)‖)

theorem pair_cost {p N M : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    (∑ d∈range N,‖packet p d M‖^2) ≤ (M:ℝ)*N+(M:ℝ)^2*T+
      2*(M:ℝ)*(large p N M T).card*N := by
  let B := large p N M T
  let v (i l : ℕ) := ((i:ℤ)-l).natAbs
  have size (i : ℕ) : ((range M).filter (fun l => v i l∈B)).card≤2*B.card := by
    let s := (range M).filter (fun l => v i l∈B)
    let f (l : ℕ) := (v i l,decide (i < l))
    have him {l : ℕ} (hl : l∈s) : f l∈B ×ˢ (univ:Finset Bool) := mem_product.mpr ⟨(mem_filter.mp hl).2,mem_univ _⟩
    have hi : Set.InjOn f s := by
      intro l hl q hq he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      change v i l=v i q at h₁
      change decide (i < l)=decide (i < q) at h₂
      by_cases h : i < l
      · have h' : i < q := of_decide_eq_true (h₂ ▸ decide_eq_true h)
        dsimp only [v] at h₁
        rw [Int.natAbs_natCast_sub_natCast_of_le h.le,Int.natAbs_natCast_sub_natCast_of_le h'.le] at h₁
        omega
      · have h' : ¬i < q := by simpa [h] using h₂.symm
        dsimp only [v] at h₁
        rw [Int.natAbs_natCast_sub_natCast_of_ge (by omega),Int.natAbs_natCast_sub_natCast_of_ge (by omega)] at h₁
        omega
    have hcard := card_le_card_of_injOn f (fun l hl => him hl) hi
    simpa [s,Nat.mul_comm] using hcard
  have row_bound (j : ℤ) : ‖horizontal p N j‖ ≤ N := by
    unfold horizontal
    apply (norm_sum_le ..).trans
    simp [row]
  have point (i l : ℕ) (hi : i < M) (hl : l < M) : (horizontal p N ((i:ℤ)-l)).re ≤
      (if l=i then (N:ℝ) else 0)+T+(if v i l∈B then (N:ℝ) else 0) := by
    by_cases he : l=i
    · subst l;simp [horizontal,row,hT,v,B,large]
    by_cases hb : v i l∈B
    · rw [if_neg he,if_pos hb]
      linarith only [Complex.re_le_norm (horizontal p N ((i:ℤ)-l)),row_bound ((i:ℤ)-l),hT]
    rw [if_neg he,if_neg hb,zero_add,add_zero]
    apply (Complex.re_le_norm _).trans
    rw [←ThetaHorizontalTable.norm_natAbs]
    apply le_of_not_gt
    intro h
    apply hb
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨Int.natAbs_pos.mpr (by omega),?_⟩,h⟩
    dsimp [v];rw [←Int.ofNat_lt,Int.natCast_natAbs,abs_lt];omega
  rw [expand]
  have one_row (i : ℕ) (hi : i∈range M) : (∑ l∈range M,(horizontal p N ((i:ℤ)-l)).re)≤
      (N:ℝ)+M*T+2*B.card*N := by
    apply (sum_le_sum (fun l hl => point i l (mem_range.mp hi) (mem_range.mp hl))).trans
    simp only [sum_add_distrib,sum_ite_eq',if_pos hi,sum_const,card_range,nsmul_eq_mul]
    rw [←sum_filter];simp only [sum_const,nsmul_eq_mul]
    have hs : (((range M).filter (fun l => v i l∈B)).card:ℝ)≤2*(B.card:ℝ) := by exact_mod_cast size i
    linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) N)]
  apply (sum_le_sum one_row).trans_eq
  simp [B];ring

theorem count {p n D A : ℕ} (hD : 0 < D) (hclass : p ≡ 1 [MOD modulus n (D^2)])
    (hA : 32 ≤ A) (hc : A*D≤(divisorsTo n (D^2)).card) :
    (A:ℝ)/32 ≤ (large p (D^2) D ((A:ℝ)*D/16)).card := by
  let B := large p (D^2) D ((A:ℝ)*D/16)
  have H := (mass (M:=D) hclass).trans (pair_cost (by positivity : 0≤(A:ℝ)*D/16))
  change _≤(D:ℝ)*(D^2:ℕ)+(D:ℝ)^2*((A:ℝ)*D/16)+2*(D:ℝ)*B.card*(D^2:ℕ) at H
  have hc' : (A:ℝ)*D≤(good n (D^2) D).card+4*(D:ℝ) := by exact_mod_cast hc.trans (many n (D^2) D)
  have h₃ : (0:ℝ)<(D:ℝ)^3 := by positivity
  have h₄ : (32:ℝ) ≤ A := by exact_mod_cast hA
  change (A:ℝ)/32≤(B.card:ℝ)
  apply le_of_mul_le_mul_right (a:=(D:ℝ)^3) _ h₃
  push_cast at H
  nlinarith only [H,mul_le_mul_of_nonneg_right hc' (sq_nonneg (D:ℝ)),mul_le_mul_of_nonneg_right h₄ h₃.le]

#print axioms pair_cost
#print axioms count
end
end Arxiv.«2501.03234».ThetaEndpointFrequencyCount
