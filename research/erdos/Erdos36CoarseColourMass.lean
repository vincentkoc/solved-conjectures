import Erdos36CommonResidueCount

/-! Coarse moving averages retain at most the original mass divided by
the compression ratio. Away from the final K cells of a partition the
two coarse colour weights add to one. -/

open Finset Erdos36 Erdos36MovingWindowWeights Erdos36CommonResidueCount

namespace Erdos36CoarseColourMass

theorem overlap_le_card (A B : Finset ℤ) (d : ℤ) : Overlap A B d ≤ A.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    exact (mem_product.mp (mem_filter.mp hx).1).1
  · intro x hx y hy eq
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    exact Prod.ext eq (by omega)

theorem one_block (A J : Finset ℤ) (a : ℤ) (L : ℕ) :
    ∑ i∈J,count A (i*(L:ℤ)+a) L ≤ A.card := by
  have h := count_residues A A J 0 a a L
  simp only [sub_zero,zero_mul,zero_add,sub_self] at h
  have bit_sq (x : ℤ) : bit A x*bit A x=bit A x := by unfold bit; split <;> norm_num
  simp only [bit_sq] at h
  simpa only [count,add_right_comm _ a] using h.trans (by exact_mod_cast overlap_le_card A A 0)

theorem total_count (A J : Finset ℤ) (L K : ℕ) :
    ∑ i∈J,count A (i*(L:ℤ)) (K*L) ≤ (K:ℝ)*A.card := by
  induction K with
  | zero => simp [count]
  | succ K ih =>
    simp only [Nat.succ_mul,count_append,sum_add_distrib,Nat.cast_add,Nat.cast_one]
    have h := one_block A J ((K*L:ℕ):ℤ) L
    linarith

theorem total_weight (A J : Finset ℤ) {L K : ℕ} (hL : 0<L) (hK : 0<K) :
    ∑ i∈J,weight A (i*(L:ℤ)) (K*L) ≤ A.card/L := by
  have l0 : (0:ℝ)<L := by exact_mod_cast hL
  have k0 : (0:ℝ)<K := by exact_mod_cast hK
  simp only [weight,←sum_div,Nat.cast_mul]
  rw [div_le_div_iff₀ (mul_pos k0 l0) l0]
  have h := mul_le_mul_of_nonneg_right (total_count A J L K) l0.le
  linarith

theorem interior {A B : Finset ℤ} {N : ℤ} {L K : ℕ} (hL : 0<L) (hK : 0<K)
    (disj : Disjoint A B) (partition : A∪B=Ico 0 (N*L))
    {i : ℤ} (lo : 0 ≤ i) (hi : i+K≤N) :
    weight A (i*(L:ℤ)) (K*L)+weight B (i*(L:ℤ)) (K*L)=1 := by
  have hsum : ∑ a∈range (K*L),(bit A (i*(L:ℤ)+a)+bit B (i*(L:ℤ)+a))
      =∑ _a∈range (K*L),(1:ℝ) := by
    apply sum_congr rfl
    intro a ha
    have ar : (a:ℤ)<(K:ℤ)*L := by exact_mod_cast mem_range.mp ha
    have inpart : i*(L:ℤ)+a ∈ A∪B := by
      rw [partition,mem_Ico]
      constructor
      · positivity
      · nlinarith only [ar,mul_le_mul_of_nonneg_right hi (by positivity : (0:ℤ)≤L)]
    have excl := Finset.disjoint_left.mp disj
    rcases mem_union.mp inpart with h | h
    · simp [bit,h,excl h]
    · have hn : i*(L:ℤ)+a∉A := fun hx => excl hx h
      simp [bit,h,hn]
  rw [weight,weight,←add_div, count,count,←sum_add_distrib,hsum]
  simp [hK.ne',hL.ne']

end Erdos36CoarseColourMass
