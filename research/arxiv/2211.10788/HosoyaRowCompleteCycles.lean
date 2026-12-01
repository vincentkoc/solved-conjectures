import HosoyaMarkedColumnFactors

/-! Count columns of a full physical row by their complete residue cycles. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Finset
open scoped Classical Function
noncomputable section

def sparseColumns (B k r : ℕ) := (Finset.range r).filter (fun a =>
  (bigFactors B (cell a (r-1-a))).card<k)

theorem complete_cycle_bound (S : Finset ℕ) (prime : ∀ q∈S,q.Prime) {B r : ℕ}
    (big : ∀ q∈S,5≤q ∧ B<witness q) (row : modulus S∣r+2) (rp : 2≤r) (k : ℕ) :
    ((sparseColumns B k r).card:ℝ)≤((r+2)/modulus S:ℕ)*(2:ℝ)^k*
      ∏ i : S,(((i:ℕ):ℝ)-1) := by
  let q : S → ℕ := fun i => i
  let : ∀ i, NeZero (q i) := fun i => ⟨(prime i i.2).ne_zero⟩
  have mp : 0 < modulus S := Finset.prod_pos (fun (i : S) _ => (prime i i.2).pos)
  let : NeZero (∏ i,q i) := ⟨mp.ne'⟩
  let bad := (Finset.univ : Finset (ZMod (modulus S))).filter
    (fun x => hitCount (ZMod.prodEquivPi q (pairwise_indices prime) x)<k)
  let f (a : ℕ) : ZMod (modulus S) × ℕ := ((a+1:ℕ),(a+1)/modulus S)
  have le : (sparseColumns B k r).card≤(bad ×ˢ Finset.range ((r+2)/modulus S)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro a ha
      obtain ⟨ha,poor⟩ := Finset.mem_filter.mp ha
      have ar := Finset.mem_range.mp ha
      have rowEq : a+(r-1-a)+3=r+2 := by omega
      have low := forced_count S prime big (a:=a) (b:=r-1-a) (rowEq.symm ▸ row) (by omega)
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,low.trans_lt poor⟩,Finset.mem_range.mpr ?_⟩
      change (a+1)/modulus S<(r+2)/modulus S
      apply (Nat.div_lt_iff_lt_mul mp).mpr
      rw [Nat.div_mul_cancel row]
      omega
    · intro a _ b _ eq
      have modEq := congrArg (fun v : ZMod (modulus S) × ℕ => v.1.val) eq
      have divEq := congrArg Prod.snd eq
      change (a+1)/modulus S=(b+1)/modulus S at divEq
      simp only [f,ZMod.val_natCast] at modEq
      have aa := Nat.mod_add_div (a+1) (modulus S)
      have bb := Nat.mod_add_div (b+1) (modulus S)
      rw [modEq,divEq] at aa;omega
  rw [Finset.card_product,Finset.card_range,mul_comm] at le
  have count := low_hit_count q (fun i => (prime i i.2).one_lt) (pairwise_indices prime) k
  have bound : (bad.card:ℝ)≤(2:ℝ)^k*∏ i : S,(((i:ℕ):ℝ)-1) := count
  calc _ ≤ (((r+2)/modulus S:ℕ):ℝ)*(bad.card:ℝ) := by exact_mod_cast le
       _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg ((r+2)/modulus S) : (0:ℝ)≤_)]

#print axioms complete_cycle_bound
end
end Arxiv.«2211.10788».DeterminantRows
