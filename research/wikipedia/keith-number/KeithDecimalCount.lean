import KeithDecimalIndexBand
import KeithDecimalValueFibers

/-! # A power saving for original Keith numbers of each decimal length -/

open Finset
namespace KeithNumber.DecimalCounts

open scoped Classical in
noncomputable def shell (d : ℕ) : Finset ℕ := (range (10^d)).filter
  (fun N ↦ (decimal N).length=d ∧ IsKeithNumber N)

theorem mem_shell {N d : ℕ} :
    N ∈ shell d ↔ (Nat.digits 10 N).length=d ∧ IsKeithNumber N := by
  classical
  constructor
  · intro h
    simpa [decimal] using (mem_filter.mp h).2
  · rintro ⟨len,h⟩
    have less := Nat.lt_base_pow_length_digits (b:=10) (m:=N) (by decide)
    rw [len] at less
    exact mem_filter.mpr ⟨mem_range.mpr less,by simpa [decimal] using len,h⟩

private theorem digit_sum_bound (N : ℕ) : (decimal N).sum ≤ 9*(decimal N).length := by
  have aux (w : List ℕ) (small : ∀ a ∈ w, a≤9) : w.sum ≤ 9*w.length := by
    induction w with
    | nil => simp
    | cons a t ih =>
      have h := small a (List.mem_cons_self ..)
      have ht := ih (fun j hj ↦ small j (List.mem_cons_of_mem _ hj))
      simp only [List.sum_cons,List.length_cons]
      omega
  refine aux _ (fun a ha ↦ ?_)
  have := Nat.digits_lt_base (b:=10) (m:=N) (by decide) (by simpa [decimal] using ha : a ∈ Nat.digits 10 N)
  omega

theorem shell_count {d : ℕ} (large : 128≤d) : (shell d).card ≤ 1440*d^2*8^d := by
  classical
  let C := 1440*d*8^d
  let R := (range d).filter (fun r ↦ 2*(r+1)≤d ∧ 10^d≤C*2^r)
  have cover : shell d ⊆ R.biUnion (candidates d) := by
    intro N hN
    obtain ⟨len,hK⟩ := mem_shell.mp hN
    have up := Nat.lt_base_pow_length_digits (b:=10) (m:=N) (by decide)
    have low := Nat.base_pow_length_digits_le 10 N (by decide) (by have := hK.2.1; omega)
    rw [len] at up low
    have ln : (decimal N).length=d := by simpa [decimal] using len
    have nz : decimal N≠[] := by
      intro h
      rw [h] at ln
      simp at ln
      omega
    obtain ⟨m,hit⟩ := original_hit hK
    change term (decimal N) (m+(decimal N).length)=N at hit
    have sumHit := hit
    rw [term_sum _ nz] at sumHit
    have maxSum := digit_sum_bound N
    rw [ln] at maxSum hit
    obtain ⟨r,band,room,saving⟩ := hit_band ln large maxSum low up sumHit
    refine mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨mem_range.mpr (by omega),room,saving⟩,
      mem_filter.mpr ⟨mem_range.mpr up,ln,?_⟩⟩
    rwa [show 4*(d+1)+r=m+d by omega]
  have count (r : ℕ) (hr : r ∈ R) : (candidates d r).card ≤ C := by
    obtain ⟨room,saving⟩ := (mem_filter.mp hr).2
    have up := (candidate_count room).trans saving
    have a : 2^r ≤ (2:ℕ)^(r+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ a).trans up) (pow_pos (by decide) _)
  have total := ((card_le_card cover).trans card_biUnion_le).trans (sum_le_sum count)
  simp only [sum_const,nsmul_eq_mul] at total
  have small : R.card ≤ d := (card_le_card (filter_subset _ _)).trans_eq (card_range d)
  exact total.trans ((Nat.mul_le_mul_right C small).trans_eq (by dsimp only [C]; ring))

end KeithNumber.DecimalCounts

#print axioms KeithNumber.DecimalCounts.mem_shell
#print axioms KeithNumber.DecimalCounts.shell_count
