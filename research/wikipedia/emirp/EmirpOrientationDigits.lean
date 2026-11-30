import FormalConjectures.Wikipedia.Emirp

/-! The endpoint digits of the pinned decimal reversal. -/
namespace Emirp.Orientation

theorem original_type : (type_of% @Emirp.infinitude_question) ↔ {p : ℕ | IsEmirp p}.Infinite :=
  Iff.rfl

theorem block_length {n k : ℕ} (lo : 10^k ≤ n) (hi : n < 10^(k+1)) :
    ((10:ℕ).digits n).length=k+1 := by
  have upper := (Nat.digits_length_le_iff (b:=10) (k:=k+1) (by decide) n).mpr hi
  have lower : ¬ ((10:ℕ).digits n).length ≤ k :=
    fun h => (Nat.not_lt_of_ge lo) ((Nat.digits_length_le_iff (b:=10) (by decide) n).mp h)
  omega

theorem reverse_leading {n k : ℕ} (lo : 10^k ≤ n) (hi : n < 10^(k+1)) :
    reverse10 n / 10^k=n%10 := by
  have len := block_length lo hi
  have nz : n≠0 := (lt_of_lt_of_le (pow_pos (by decide : 0 < 10) k) lo).ne'
  have ds := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) nz
  let t := (10:ℕ).digits (n/10)
  have tl : t.length=k := by
    rw [ds,List.length_cons] at len
    exact Nat.succ.inj len
  have small : Nat.ofDigits 10 t.reverse < 10^k := by
    apply Nat.mapsTo_ofDigits (by decide : 1<10) k
    exact ⟨by simp [tl],fun j hj => Nat.digits_lt_base (by decide : 1<10) (List.mem_reverse.mp hj)⟩
  unfold reverse10
  rw [ds,List.reverse_cons,Nat.ofDigits_append]
  change (Nat.ofDigits 10 t.reverse+10^t.reverse.length*Nat.ofDigits 10 [n%10])/10^k=n%10
  simp only [List.length_reverse,tl,Nat.ofDigits_singleton]
  rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt small,Nat.zero_add]

theorem low_window {p k : ℕ} (lo : 10^k ≤ p) (hi : p < 2*10^k)
    (smaller : reverse10 p < p) : p%10 ≤ 1 := by
  have top : p < 10^(k+1) := by rw [pow_succ']; omega
  have h : reverse10 p / 10^k < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (smaller.trans hi)
  rw [reverse_leading lo top] at h
  omega

theorem high_window {p k : ℕ} (lo : 9*10^k ≤ p) (hi : p < 10^(k+1))
    (last : p%10 < 9) : reverse10 p < p := by
  have start : 10^k ≤ p := by omega
  have h : reverse10 p / 10^k < 9 := (reverse_leading start hi) ▸ last
  exact ((Nat.div_lt_iff_lt_mul (by positivity)).mp h).trans_le lo

#print axioms Emirp.Orientation.original_type
#print axioms Emirp.Orientation.block_length
#print axioms Emirp.Orientation.reverse_leading
#print axioms Emirp.Orientation.low_window
#print axioms Emirp.Orientation.high_window

end Emirp.Orientation
