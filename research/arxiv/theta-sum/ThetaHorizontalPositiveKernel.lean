import ThetaHorizontalTable

/-! The positive trigonometric kernel detects an actual short multiplier among the horizontal sums. -/
namespace Arxiv.«2501.03234».ThetaHorizontalPositiveKernel
open Finset Complex ThetaAdditiveReciprocity ThetaHorizontalTable
open scoped ComplexConjugate
noncomputable section

def packet (p d M : ℕ) : ℂ := ∑ i∈range M,row p d (i:ℤ)

theorem difference (p d i l : ℕ) :
    row p d (i:ℤ)*conj (row p d (l:ℤ))=row p d ((i:ℤ)-l) := by
  let : NeZero (4*(d+1)) := ⟨by omega⟩
  unfold row
  rw [←AddChar.map_neg_eq_conj,←AddChar.map_add_eq_mul]
  congr 1
  push_cast
  ring

theorem expand (p N M : ℕ) : ∑ d∈range N,‖packet p d M‖^2 =
    ∑ i∈range M,∑ l∈range M,(horizontal p N ((i:ℤ)-l)).re := by
  have h (d : ℕ) : ‖packet p d M‖^2 =
      ∑ i∈range M,∑ l∈range M,(row p d ((i:ℤ)-l)).re := by
    have he := congrArg re (Complex.mul_conj (packet p d M))
    simp only [packet,map_sum,sum_mul,mul_sum,difference,Complex.re_sum,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq] at he
    exact he.symm.trans sum_comm
  simp_rw [h,horizontal,Complex.re_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  exact sum_comm

theorem upper {p N M : ℕ} {T : ℝ} (hT : 0≤T)
    (h : ∀ j∈Ico 1 M,‖horizontal p N (j:ℤ)‖≤T) :
    (∑ d∈range N,‖packet p d M‖^2) ≤ (M:ℝ)*N+(M:ℝ)^2*T := by
  rw [expand]
  have point (i l : ℕ) (hi : i<M) (hl : l<M) :
      (horizontal p N ((i:ℤ)-l)).re ≤ (if l=i then (N:ℝ) else 0)+T := by
    by_cases he : l=i
    · subst l
      simp [horizontal,row,hT]
    · simp only [if_neg he,zero_add]
      apply (Complex.re_le_norm _).trans
      rw [←norm_natAbs]
      apply h
      rw [mem_Ico]
      have hh : ((i:ℤ)-l).natAbs<M := by
        rw [←Int.ofNat_lt,Int.natCast_natAbs,abs_lt]
        omega
      exact ⟨Int.natAbs_pos.mpr (by omega),hh⟩
  calc
    _ ≤ ∑ i∈range M,∑ l∈range M,((if l=i then (N:ℝ) else 0)+T) :=
      sum_le_sum fun i hi => sum_le_sum fun l hl => point i l (mem_range.mp hi) (mem_range.mp hl)
    _ = _ := by
      simp only [sum_add_distrib,sum_ite_eq',sum_const,card_range,nsmul_eq_mul]
      have hh : (∑ i∈range M,if i∈range M then (N:ℝ) else 0)=(M:ℝ)*N := by
        calc
          _ = ∑ _i∈range M,(N:ℝ) := sum_congr rfl (fun i hi => if_pos hi)
          _ = _ := by simp
      rw [hh];ring

#print axioms difference
#print axioms expand
#print axioms upper
end
end Arxiv.«2501.03234».ThetaHorizontalPositiveKernel
