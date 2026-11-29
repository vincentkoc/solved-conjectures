import Mathlib

/-! # The mass of the mean slice in finite independent sampling -/

open scoped Pointwise

open Finset
namespace Green51PartitionFailure

def bin_term (k j : ℕ) (p : ℝ) : ℝ :=
  k.choose j * p^j*(1-p)^(k-j)

theorem adjacent_term {k j : ℕ} (hj : j < k) (p : ℝ) :
    bin_term k (j+1) p*((j+1:ℕ):ℝ)*(1-p)=bin_term k j p*((k-j:ℕ):ℝ)*p := by
  have eq' := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq k j)
  push_cast only [Nat.cast_mul] at eq'
  unfold bin_term
  rw [show k-j=k-(j+1)+1 by omega,pow_succ (1-p),pow_succ p]
  rw [show k-(j+1)+1=k-j by omega]
  linear_combination (p^j*p*(1-p)^(k-(j+1))*(1-p))*eq'

theorem mean_mode {k m j : ℕ} (hm : 0 < m) (hk : m < k) (hj : j ≤ k) :
    bin_term k j ((m:ℝ)/k) ≤ bin_term k m ((m:ℝ)/k) := by
  let p : ℝ := m/k
  have kr : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have mr : (0:ℝ) < m := by exact_mod_cast hm
  have mk : (m:ℝ) < k := by exact_mod_cast hk
  have pp : 0 < p := div_pos mr kr
  have qq : 0 < 1-p := sub_pos.mpr ((div_lt_one kr).mpr mk)
  have pk : p*(k:ℝ)=m := div_mul_cancel₀ _ kr.ne'
  have nn (i : ℕ) : 0 ≤ bin_term k i p := by unfold bin_term;positivity
  have ratio (i : ℕ) (hi : i < k) := adjacent_term hi p
  have up (i : ℕ) (hi : i < m) : bin_term k i p ≤ bin_term k (i+1) p := by
    have h := ratio i (hi.trans hk)
    push_cast [Nat.cast_sub (show i ≤ k by omega)] at h
    have b : ((i:ℝ)+1)*(1-p) ≤ ((k:ℝ)-i)*p := by
      have c : (i:ℝ)+1 ≤ m := by exact_mod_cast (show i+1 ≤ m by omega)
      nlinarith only [c,pp,pk]
    apply le_of_mul_le_mul_right (a:=((i:ℝ)+1)*(1-p))
    · calc _ ≤ bin_term k i p*(((k:ℝ)-i)*p) := mul_le_mul_of_nonneg_left b (nn _)
           _ = _ := by simpa only [mul_assoc] using h.symm
    · positivity
  have down (i : ℕ) (lo : m ≤ i) (hi : i < k) : bin_term k (i+1) p ≤ bin_term k i p := by
    have h := ratio i hi
    push_cast [Nat.cast_sub hi.le] at h
    have b : ((k:ℝ)-i)*p ≤ ((i:ℝ)+1)*(1-p) := by
      have c : (m:ℝ) ≤ i := by exact_mod_cast lo
      nlinarith only [c,qq,pk]
    apply le_of_mul_le_mul_right (a:=((i:ℝ)+1)*(1-p))
    · calc _ = bin_term k i p*(((k:ℝ)-i)*p) := by simpa only [mul_assoc] using h
           _ ≤ _ := mul_le_mul_of_nonneg_left b (nn _)
    · positivity
  rcases le_total j m with low|high
  · have walk (x : ℕ) (h : j ≤ x) : x ≤ m → bin_term k j p ≤ bin_term k x p := by
      induction x,h using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i _ ih => exact fun stop => (ih (by omega)).trans (up i (by omega))
    exact walk m low le_rfl
  · have walk (x : ℕ) (h : m ≤ x) : x ≤ k → bin_term k x p ≤ bin_term k m p := by
      induction x,h using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i lower ih => exact fun stop => (down i lower (by omega)).trans (ih (by omega))
    exact walk j high hj

theorem mean_slice_mass {k m : ℕ} (hm : 0 < m) (hk : m < k) :
    1 ≤ (k+1:ℝ)*bin_term k m ((m:ℝ)/k) := by
  let p : ℝ := m/k
  have total : ∑ j∈range (k+1),bin_term k j p=1 := by
    simpa [bin_term,mul_comm,mul_left_comm,mul_assoc] using (add_pow p (1-p) k).symm
  have cmp := sum_le_sum (s:=range (k+1)) (fun j hj => mean_mode hm hk (by simpa using (mem_range.mp hj) : j ≤ k))
  rw [total] at cmp
  simpa [p] using cmp

end Green51PartitionFailure

#print axioms Green51PartitionFailure.bin_term
#print axioms Green51PartitionFailure.adjacent_term
#print axioms Green51PartitionFailure.mean_mode
#print axioms Green51PartitionFailure.mean_slice_mass
