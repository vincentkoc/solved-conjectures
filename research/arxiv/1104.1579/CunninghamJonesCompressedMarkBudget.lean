import CunninghamJonesCompressedCoefficients
import CunninghamJonesSmoothOrbitCosets

/-! A quotient of period Q=N/s charges s² copies of a marked square
whenever the full reduction fibre belongs to the coefficient's orbit. -/

namespace CunninghamChain.CyclicJones
open Finset Function

def foldWeight (N Q s : ℕ) (c z : ℤ) : ℕ :=
  if Int.gcd (960*(z-c)) (N:ℤ) ∣ Q then s^2 else 0

theorem compressed_mark {N Q s : ℕ} [NeZero N] [NeZero Q] (prod : N=Q*s) (dv : Q∣N)
    (H : Cyc ℤ N) (C z : ℤ) (inv : ∀ x u : ZMod N,H.coeff (x+960*u*(x-C))=H.coeff x) :
    (foldWeight N Q s C z:ℤ)*(H.coeff (z:ZMod N))^2≤((compress dv H).coeff (z:ZMod Q))^2 := by
  by_cases hit : Int.gcd (960*(z-C)) (N:ℤ)∣Q
  · let S := univ.filter (fun i => ZMod.castHom dv (ZMod Q) i=ZMod.castHom dv (ZMod Q) (z:ZMod N))
    have same (i : ZMod N) (hs : i∈S) : H.coeff i=H.coeff (z:ZMod N) :=
      fibre_constant dv H inv hit (mem_filter.mp hs).2
    have eq := compress_coeff dv H (z:ZMod N)
    change (compress dv H).coeff (ZMod.castHom dv (ZMod Q) (z:ZMod N))=∑ i ∈ S,H.coeff i at eq
    rw [map_intCast,sum_congr rfl same,Finset.sum_const,nsmul_eq_mul] at eq
    have size : s≤S.card := fibre_card_lower prod dv _
    have sq : (s:ℤ)^2≤(S.card:ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left size 2
    simp only [foldWeight,if_pos hit,Nat.cast_pow,eq,mul_pow]
    exact mul_le_mul_of_nonneg_right sq (sq_nonneg _)
  · simpa only [foldWeight,if_neg hit,Nat.cast_zero,zero_mul] using sq_nonneg ((compress dv H).coeff (z:ZMod Q))

theorem folded_marks {N Q s : ℕ} [NeZero N] [NeZero Q] (prod : N=Q*s)
    (H : Cyc ℤ N) (norm : H*scale (-1) H=341^2) (C : ℤ)
    (inv : ∀ x u : ZMod N,H.coeff (x+960*u*(x-C))=H.coeff x)
    {I : Type*} [Fintype I] (z : I→ℤ) (inj : Injective (fun i => (z i:ZMod Q))) :
    ∑ i,(foldWeight N Q s C (z i):ℤ)*(H.coeff (z i:ZMod N))^2≤116281 := by
  classical
  let dv : Q∣N := ⟨s,prod⟩
  let F := fun i => (z i:ZMod Q)
  calc
    _ ≤ ∑ i,((compress dv H).coeff (F i))^2 :=
      sum_le_sum fun i _ => compressed_mark prod dv H C (z i) inv
    _ = ∑ u ∈ univ.image F,((compress dv H).coeff u)^2 :=
      by rw [sum_image (fun _ _ _ _ eq => inj eq)]
    _ ≤ ∑ u,((compress dv H).coeff u)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := compress_square_total dv H norm

theorem two_sided_fold {N Q s n : ℕ} [NeZero N] [NeZero Q] (prod : N=Q*s)
    (width : 2*n≤Q) (H : Cyc ℤ N) (norm : H*scale (-1) H=341^2) (C : ℤ)
    (inv : ∀ x u : ZMod N,H.coeff (x+960*u*(x-C))=H.coeff x) :
    ∑ k ∈ range n, ((foldWeight N Q s C k:ℤ)*(H.coeff (k:ZMod N))^2+
      (foldWeight N Q s C (-1-(k:ℤ)):ℤ)*(H.coeff (-1-(k:ZMod N)))^2) ≤116281 := by
  let z : Fin n ⊕ Fin n → ℤ := Sum.elim (fun k => (k.val:ℤ)) (fun k => -1-(k.val:ℤ))
  have raw : Injective z := by
    rintro (i|i) (j|j) eq <;> simp [z] at eq ⊢ <;> omega
  have small (i j) : z i-z j < Q := by
    rcases i with i|i <;> rcases j with j|j <;> simp [z] <;> omega
  have inj : Injective (fun i => (z i:ZMod Q)) := by
    intro i j eq
    apply raw
    obtain ⟨k,h⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp eq
    have a := small i j
    have b := small j i
    rcases lt_trichotomy k 0 with neg|zero|pos
    · have := Int.mul_le_mul_of_nonneg_left (show k≤ -1 by omega) (by positivity : (0:ℤ)≤Q)
      omega
    · rw [zero,mul_zero] at h;omega
    · have := Int.mul_le_mul_of_nonneg_left (show 1≤k by omega) (by positivity : (0:ℤ)≤Q)
      omega
  have h := folded_marks prod H norm C inv z inj
  simp only [Fintype.sum_sum_type,z,Sum.elim_inl,Sum.elim_inr,Int.cast_natCast,Int.cast_sub,
    Int.cast_neg,Int.cast_one] at h
  rw [Finset.sum_add_distrib,←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  exact h

#print axioms compressed_mark
#print axioms folded_marks
#print axioms two_sided_fold
end CunninghamChain.CyclicJones
