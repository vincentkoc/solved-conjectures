import MahlerFiniteCylinders
import MahlerBlockMass

/-! # Counting the actual half-open strips that pass a finite Mahler test -/

open Finset Filter
open scoped Topology
namespace Mahler32.Survivors

def survives (k m : ℕ) : Prop :=
  ∃ y : ℝ, (m:ℝ) ≤ y ∧ y < (m:ℝ)+1 ∧ ∀ j≤k, Int.fract (y*(3/2)^j)<1/2

open scoped Classical in
noncomputable def strips (k a : ℕ) : Finset ℕ := (range (2^k)).filter fun j => survives k (a+j)

theorem survives_iff (k m : ℕ) : survives k m ↔ 0 < cap k m := by
  constructor
  · rintro ⟨y,hy⟩
    have r : reaches k m (2*(y*(3/2)^k-(orbit k m:ℝ))) :=
      ⟨y,path_iff_fractional.mpr hy,by ring⟩
    obtain ⟨h,h'⟩ := (reaches_iff _ _ _).mp r
    exact h.trans_lt h'
  · intro h
    obtain ⟨y,hy,_⟩ := (reaches_iff k m 0).mpr ⟨le_rfl,h⟩
    exact ⟨y,path_iff_fractional.mp hy⟩

theorem strips_card (k a : ℕ) : ((strips k a).card:ℝ) = liveCount k a := by
  classical
  simp only [strips,card_filter,Nat.cast_sum,liveCount]
  apply sum_congr rfl
  intro j _
  by_cases h : survives k (a+j)
  · simp [h,live,(survives_iff _ _).mp h]
  · simp [h,live,mt (survives_iff _ _).mpr h]

theorem finite_sides (k a : ℕ) :
    (3/2:ℝ)^k ≤ (strips k a).card ∧ ((strips k a).card:ℝ) ≤ 3*(3/2:ℝ)^k-2 := by
  rw [strips_card]
  exact ⟨count_lower k a,count_upper k a⟩

theorem unique_in_strip {m : ℕ} {y z : ℝ}
    (hy : ∀ k, path k m y) (hz : ∀ k, path k m z) : y=z := by
  have dist (k : ℕ) : |y-z| ≤ (2/3:ℝ)^k := by
    obtain ⟨l,r⟩ := hy k k le_rfl
    obtain ⟨l',r'⟩ := hz k k le_rfl
    have diff : |(y-z)*(3/2)^k| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [l,r,l',r']
    have positive : 0 < (3/2:ℝ)^k := by positivity
    rw [abs_mul,abs_of_pos positive] at diff
    refine ((le_div_iff₀ positive).mpr diff).trans_eq ?_
    rw [one_div,← inv_pow]
    norm_num
  have tend := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2/3) (by norm_num)
  have bound := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x:=|y-z|)) tend dist
  exact sub_eq_zero.mp (abs_nonpos_iff.mp bound)

theorem original_path {x : ℝ} (hx : IsZNumber x) (k : ℕ) :
    path k ⌊(3/2)*x⌋₊ ((3/2)*x) := by
  apply path_iff_fractional.mpr
  refine ⟨Nat.floor_le (by linarith only [hx.1]),Nat.lt_floor_add_one _,?_⟩
  intro j _
  convert hx.2 (j+1) (by omega) using 2 <;> first | rfl | rw [pow_succ]; ring

end Mahler32.Survivors

#print axioms Mahler32.Survivors.survives_iff
#print axioms Mahler32.Survivors.strips_card
#print axioms Mahler32.Survivors.finite_sides
#print axioms Mahler32.Survivors.unique_in_strip
#print axioms Mahler32.Survivors.original_path
