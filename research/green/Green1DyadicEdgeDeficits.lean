import Mathlib

/-! Counting empty adjacent positions on finitely many independent doubling chains. -/

open Finset

namespace Green1DyadicEdgeDeficits

theorem sum_step (s e : ℕ → ℕ) (K : ℕ) (hd : ∀ i, s i+s (i+1)+e i=K) (n : ℕ) :
    2*(∑ i ∈ range n, s i)+s n+(∑ i ∈ range n,e i)=n*K+s 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ,Nat.succ_mul]
    have := hd n
    omega

theorem holes_in_blocks (e : ℕ → ℕ) {H : ℕ}
    (he : ∀ start, ∃ j < H, 0 < e (start+j)) (n : ℕ) : n/H ≤ ∑ i ∈ range n, e i := by
  have hb (q : ℕ) : q ≤ ∑ i ∈ range (q*H),e i := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul,Finset.sum_range_add]
      obtain ⟨j,hj,hh⟩ := he (q*H)
      have hl := Finset.single_le_sum (s := range H) (f := fun j => e (q*H+j))
        (fun i _ => Nat.zero_le _) (mem_range.mpr hj)
      omega
  apply (hb (n/H)).trans
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.div_mul_le_self n H))
  exact fun _ _ _ => Nat.zero_le _

theorem total_gap (s : ℕ → ℕ) (K : ℕ) (cap : ∀ i, s i+s (i+1) ≤ K)
    {H : ℕ} (hole : ∀ t, ∃ j < H, s (t+j)+s (t+j+1)<K) (n : ℕ) :
    2*(∑ i ∈ range n,s i)+n/H ≤ (n+1)*K := by
  let e (i : ℕ) := K-(s i+s (i+1))
  have he : ∀ i, s i+s (i+1)+e i=K := fun i => by dsimp [e]; have := cap i; omega
  have hw (t : ℕ) : ∃ j < H, 0<e (t+j) := by
    obtain ⟨j,hj,hh⟩ := hole t
    exact ⟨j,hj,by dsimp [e]; omega⟩
  have hc := sum_step s e K he n
  have h := holes_in_blocks e hw n
  have h₀ := cap 0
  rw [Nat.add_mul,one_mul]
  omega

end Green1DyadicEdgeDeficits
