import FormalConjectures.Wikipedia.Goormaghtigh

/-! # Ordering two odd repunit representations and testing prime values -/

namespace Goormaghtigh.OddLength
open Finset

/-- Two nontrivial odd lengths in distinct integer bases. -/
def OddCollision (N : ℕ) : Prop :=
  ∃ x y k l : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ x≠y ∧ 0 < k ∧ 0 < l ∧
    repunit x (2*k+1)=N ∧ repunit y (2*l+1)=N

theorem in_original {N : ℕ} (h : OddCollision N) : IsGoormaghtighNumber N := by
  obtain ⟨x,y,k,l,hx,hy,ne,hk,hl,ex,ey⟩ := h
  exact ⟨x,y,2*k+1,2*l+1,hx,hy,ne,by omega,by omega,ex,ey⟩

private theorem many_digits {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m) : 1 < repunit b m := by
  have inc := sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
    (f:=fun i : ℕ ↦ b^i) (fun _ _ _ ↦ Nat.zero_le _)
  change 1 < ∑ i ∈ range m,b^i
  apply lt_of_lt_of_le _ inc
  simp [sum_range_succ];omega

private theorem double_length (b m : ℕ) :
    repunit b (m+m)=repunit b m*(b^m+1) := by
  unfold repunit
  rw [sum_range_add]
  simp_rw [pow_add]
  rw [←mul_sum];ring

/-- Every nontrivial repunit representation of a prime has odd length. -/
theorem prime_odd_length {b d : ℕ} (hb : 2 ≤ b) (hd : 3 ≤ d) (hp : (repunit b d).Prime) : Odd d := by
  by_contra! even
  obtain ⟨m,rfl⟩ := (Nat.not_odd_iff_even.mp even)
  rw [double_length,Nat.prime_mul_iff] at hp
  have size := many_digits hb (show 2 ≤ m by omega)
  have bp : 0 < b^m := pow_pos (by omega) _
  rcases hp with h|h <;> omega

theorem prime_in_odd {N : ℕ} (hp : N.Prime) (h : IsGoormaghtighNumber N) : OddCollision N := by
  obtain ⟨x,y,m,n,hx,hy,ne,hm,hn,ex,ey⟩ := h
  obtain ⟨k,hk⟩ := prime_odd_length hx hm (ex ▸ hp)
  obtain ⟨l,hl⟩ := prime_odd_length hy hn (ey ▸ hp)
  exact ⟨x,y,k,l,hx,hy,ne,by omega,by omega,hk ▸ ex,hl ▸ ey⟩

private theorem strict_base {x y d : ℕ} (xy : x < y) (hd : 2 ≤ d) : repunit x d < repunit y d := by
  apply sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left xy.le i)
  exact ⟨1,mem_range.mpr (by omega),by simpa⟩

private theorem mono_length {b d e : ℕ} (de : d ≤ e) : repunit b d ≤ repunit b e :=
  sum_le_sum_of_subset_of_nonneg (Finset.range_mono de) (fun _ _ _ ↦ Nat.zero_le _)

/-- The smaller base necessarily has more digits. -/
theorem ordered_witness {N : ℕ} (h : OddCollision N) :
    ∃ x y k l : ℕ, 2 ≤ x ∧ x < y ∧ 0 < l ∧ l < k ∧
      repunit x (2*k+1)=N ∧ repunit y (2*l+1)=N := by
  obtain ⟨x,y,k,l,hx,hy,ne,hk,hl,ex,ey⟩ := h
  have order {x y k l : ℕ} (xy : x < y) (hk : 0 < k)
      (eq : repunit x (2*k+1)=repunit y (2*l+1)) : l < k := by
    by_contra! hle
    have base := strict_base xy (show 2≤2*k+1 by omega)
    have leng := mono_length (b:=y) (show 2*k+1≤2*l+1 by omega)
    omega
  rcases Nat.lt_or_gt_of_ne ne with a|a
  · exact ⟨x,y,k,l,hx,a,hl,order a hk (ex.trans ey.symm),ex,ey⟩
  · exact ⟨y,x,l,k,hy,a,hk,order a hl (ey.trans ex.symm),ey,ex⟩

end Goormaghtigh.OddLength

#print axioms Goormaghtigh.OddLength.in_original
#print axioms Goormaghtigh.OddLength.prime_odd_length
#print axioms Goormaghtigh.OddLength.prime_in_odd
#print axioms Goormaghtigh.OddLength.ordered_witness
