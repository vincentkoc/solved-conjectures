import ThetaHardyThresholdSandwich
import ThetaRowCorrelations
import ThetaUniformWindows

/-! At every denominator, the full upper triangular signed label count has linear discrepancy. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyWedgeCounts
open ThetaHardyExtremeCutoff ThetaRowCorrelations ThetaUniformWindows

def polarity (n : ℕ) (z : ℕ × ℕ) : ℝ := if z.2=1 then 1 else (wave n z.2 z.1:ℝ)
def wedge (H : ℕ) := (labels H).filter fun z => z.2≤z.1
def charge (n H : ℕ) := ∑ z∈wedge H,polarity n z

def sample (n b u : ℕ) : ℝ := if b=1 then (if u%2=1 then 1 else 0) else (wave n b u:ℝ)
def slice (n H b : ℕ) : ℝ := ∑ u∈Icc b (H/b),sample n b u

lemma wave_small (n b u : ℕ) : |(wave n b u:ℝ)|≤1 := by
  unfold wave ThetaCotangentTriangle.reciprocalSign
  split_ifs <;> norm_num

lemma off {n b u : ℕ} (h : ¬(u%2=1 ∧ b%2=1 ∧ u.Coprime b)) : sample n b u=0 := by
  by_cases H : b=1
  · subst b;simp [sample] at *
    tauto
  · simp only [sample,if_neg H,wave]
    rw [if_neg (by tauto),Int.cast_zero]

lemma partial_bound {b : ℕ} (hb : 1<b) (n N : ℕ) :
    |∑ u∈range N,(wave n b u:ℝ)| ≤ 2*b := by
  let v (j : ℕ) : ℝ := wave n b j
  have pref := period_prefix (by omega : 0<b) v (fun j => by simpa [v,Real.norm_eq_abs] using wave_small n b j)
    (fun i => by simp [v,wave_period])
    (reflect_period v (by simp [v,wave]) (fun t ht => by simp [v,wave_reflect hb n ht]))
  cases N with
  | zero => simp
  | succ N =>
    rw [sum_range_succ']
    simpa [v,wave,Real.norm_eq_abs] using pref N

lemma slice_bound {b : ℕ} (hb : 1<b) (n H : ℕ) : |slice n H b|≤4*b := by
  by_cases le : b≤H/b
  · have e : Icc b (H/b)=Ico b (H/b+1) := by ext i;simp
    rw [slice,e,sum_Ico_eq_sub _ (by omega)]
    simp only [sample,if_neg (by omega : b≠1)]
    exact (abs_sub _ _).trans (by linarith only [partial_bound hb n (H/b+1),partial_bound hb n b])
  · simp [slice,Finset.Icc_eq_empty_of_lt (lt_of_not_ge le)]

lemma slice_empty {H b : ℕ} (hb : H.sqrt<b) (n : ℕ) : slice n H b=0 := by
  have bp : 0<b := by omega
  have h : H/b<b := (Nat.div_lt_iff_lt_mul bp).mpr (Nat.sqrt_lt.mp hb)
  simp [slice,Icc_eq_empty_of_lt h]

lemma row_identity (n H b : ℕ) (hb : b∈Icc 1 H) :
    (∑ u∈Icc 1 H, if u%2=1 ∧ b%2=1 ∧ u.Coprime b ∧ u*b≤H ∧ b≤u
      then polarity n (u,b) else 0)=slice n H b := by
  have bp := (mem_Icc.mp hb).1
  have sub : Icc b (H/b) ⊆ Icc 1 H := fun u hu => mem_Icc.mpr
    ⟨bp.trans (mem_Icc.mp hu).1,(mem_Icc.mp hu).2.trans (Nat.div_le_self ..)⟩
  rw [slice,←sum_filter]
  let A := (Icc 1 H).filter fun u => u%2=1 ∧ b%2=1 ∧ u.Coprime b ∧ u*b≤H ∧ b≤u
  have inc : A ⊆ Icc b (H/b) := by
    intro u hu
    obtain ⟨_,_,_,_,h,t⟩ := mem_filter.mp hu
    exact mem_Icc.mpr ⟨t,(Nat.le_div_iff_mul_le bp).mpr h⟩
  calc
    _ = ∑ u∈A,sample n b u := by
      apply sum_congr rfl
      intro u hu
      obtain ⟨_,ho,_,_,_,_⟩ := mem_filter.mp hu
      simp [polarity,sample,ho]
    _ = _ := sum_subset inc (by
      intro u hu hx
      have le := mem_Icc.mp hu
      apply off
      rintro ⟨a,b',c⟩
      exact hx (mem_filter.mpr ⟨sub hu,a,b',c,(Nat.le_div_iff_mul_le bp).mp le.2,le.1⟩))

theorem slices (n H : ℕ) : charge n H=∑ b∈Icc 1 H,slice n H b := by
  unfold charge wedge labels
  rw [filter_filter,sum_filter,sum_product,sum_comm]
  apply sum_congr rfl
  intro b hb
  simpa only [and_assoc] using row_identity n H b hb

theorem bound (n H : ℕ) : |charge n H|≤5*H := by
  rw [slices]
  apply (abs_sum_le_sum_abs _ _).trans
  have sub : Icc 1 H.sqrt ⊆ Icc 1 H := Icc_subset_Icc_right (Nat.sqrt_le_self H)
  rw [←sum_subset sub (by
    intro b hb h;have bp := (mem_Icc.mp hb).1
    have h' : H.sqrt<b := by simpa [mem_Icc,bp] using h
    rw [slice_empty h',abs_zero])]
  calc
    _ ≤ ∑ b∈Icc 1 H.sqrt, ((if b=1 then (H:ℝ) else 0)+4*H.sqrt) := by
      apply sum_le_sum
      intro b hb
      obtain ⟨bp,bh⟩ := mem_Icc.mp hb
      by_cases z : b=1
      · subst b
        have z : |slice n H 1|≤H := by
          unfold slice
          apply (abs_sum_le_sum_abs _ _).trans
          calc
            _ ≤ ∑ _u∈Icc 1 (H/1),(1:ℝ) := sum_le_sum (fun u _ => by simp [sample];split_ifs <;> norm_num)
            _ = _ := by simp
        simpa using (z.trans (le_add_of_nonneg_right (by positivity : 0≤4*(H.sqrt:ℝ))))
      · simp only [if_neg z,zero_add]
        exact (slice_bound (by omega) n H).trans (by exact_mod_cast Nat.mul_le_mul_left 4 bh)
    _ ≤ _ := by
      rw [sum_add_distrib]
      simp only [sum_ite_eq',sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      have sq : (H.sqrt:ℝ)*H.sqrt≤H := by exact_mod_cast Nat.sqrt_le H
      split_ifs <;> nlinarith only [sq,Nat.cast_nonneg (α:=ℝ) H]

#print axioms slices
#print axioms bound
end Arxiv.«2501.03234».ThetaHardyWedgeCounts
