import Green53AffineBlockingDimension
import Green53MedianSyndromeStars
import Green53MedianCapCardinality

/-! # The physical sumset and its largest affine subspace -/

open scoped Pointwise

open Finset Green53BasisHoles Green53ExactMedianCaps
namespace Green53MedianAffineBlocking
open scoped Classical
local notation "F" => ZMod 2

noncomputable def double_dimension {K n : ℕ} (b : Fin K → Frame n) (c : Fin K → Cube n)
    (T : Finset (Cube n)) :=
  maxCosetDim F (Cube n) (erased_uncovered b c (n/2) T+erased_uncovered b c (n/2) T)

theorem omitted_complement {K n R : ℕ} (b : Fin K → Frame n) (c : Fin K → Cube n)
    (T : Finset (Cube n)) :
    (omitted b c R T : Set (Cube n))ᶜ=erased_uncovered b c R T+erased_uncovered b c R T := by
  classical
  ext x
  simp [omitted]

theorem median_dimension {K n : ℕ} (b : Fin K → Frame n) (c : Fin K → Cube n)
    (T : Finset (Cube n)) :
    double_dimension b c T=maxCosetDim F (Cube n) (omitted b c (n/2) T : Set (Cube n))ᶜ := by
  rw [omitted_complement]; rfl

theorem odd_dimension {K n : ℕ} (pos : 0<K) (len : K≤n) (odd : n%2=1)
    {b : Fin K → Frame n} (good : exact_caps b) (c : Fin K → Cube n)
    (T : Finset (Cube n)) (small : 2*T.card<2^(n/4)) : double_dimension b c T=n-1 := by
  classical
  let B := omitted b c (n/2) T
  have size : B.card=K := by simpa [B,show ¬n%2=0 by omega] using median_count good c T small
  have missing : ¬blocks 1 B := by
    intro hits
    have many := binary_blocking_lower (by omega : 1≤n) B hits
    norm_num at many
    omega
  have zero : blocks 0 B := by
    intro Q _ w
    obtain ⟨p,hp⟩ := card_pos.mp (show 0<B.card by omega)
    exact ⟨p,hp,Subsingleton.elim _ _⟩
  rw [median_dimension]
  exact le_antisymm (blocking_dimension (Nat.zero_le n) zero) (missing_dimension missing)

theorem sparse_dimension {K n s : ℕ} (even : n%2=0) (sn : s≤n)
    (low : K*(n+1)<(2^s-1)*(n-s+1)+1) {b : Fin K → Frame n} (good : exact_caps b)
    (c : Fin K → Cube n) (T : Finset (Cube n)) (small : 2*T.card<2^(n/4)) :
    n-s≤double_dimension b c T := by
  rw [median_dimension]
  apply missing_dimension
  intro hits
  have count := median_count good c T small
  rw [if_pos even] at count
  exact (not_lt_of_ge ((binary_blocking_lower sn _ hits).trans count.le)) low

theorem even_blocked_dimension {K n d : ℕ} (even : n%2=0) (dn : d≤n)
    {b : Fin K → Frame n} (full : all_columns b d) (c : Fin K → Cube n) (T : Finset (Cube n)) :
    double_dimension b c T≤n-(d+1) := by
  rw [median_dimension]
  exact blocking_dimension dn (omitted_blocks full (by omega) c T)

end Green53MedianAffineBlocking

#print axioms Green53MedianAffineBlocking.double_dimension
#print axioms Green53MedianAffineBlocking.omitted_complement
#print axioms Green53MedianAffineBlocking.median_dimension
#print axioms Green53MedianAffineBlocking.odd_dimension
#print axioms Green53MedianAffineBlocking.sparse_dimension
#print axioms Green53MedianAffineBlocking.even_blocked_dimension
