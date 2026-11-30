import NearSquarePrimePowerRoots

/-! Uniform counts of prime-power divisors along every translated input interval. -/
namespace PrimesAndPerfectSquares.PrimitiveFactors
open Finset

theorem translated_count {q : ℕ} [NeZero q] (A N : ℕ) (R : Finset (ZMod q)) :
    ((range N).filter (fun i => ((A+i:ℕ):ZMod q) ∈ R)).card ≤ R.card * (N/q+1) := by
  let S := (range N).filter (fun i => ((A+i:ℕ):ZMod q) ∈ R)
  let T := R ×ˢ range (N/q+1)
  have h : S.card ≤ T.card := by
    apply card_le_card_of_injOn (fun i : ℕ => (((A+i:ℕ):ZMod q),i/q))
    · intro i hi
      obtain ⟨lt,mem⟩ := mem_filter.mp hi
      exact mem_product.mpr ⟨mem,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp lt).le))⟩
    · intro i _ j _ e
      have coords := congrArg Prod.fst e
      change ((A+i:ℕ):ZMod q) = ((A+j:ℕ):ZMod q) at coords
      push_cast at coords
      have mods := (ZMod.natCast_eq_natCast_iff' i j q).mp (add_left_cancel coords)
      have quo := congrArg Prod.snd e
      change i/q = j/q at quo
      have recombine := Nat.mod_add_div i q
      rw [mods,quo,Nat.mod_add_div] at recombine
      exact recombine.symm
  simpa [S,T] using h

theorem odd_power_window {p k : ℕ} [NeZero p] (hp : p.Prime) (odd : 2<p) (hk : 0<k)
    (A N : ℕ) : ((range N).filter (fun i => p^k ∣ (A+i)^2+1)).card ≤ 2*(N/p^k+1) := by
  classical
  let R := univ.filter (fun x : ZMod (p^k) => x^2 = -1)
  have fromR := translated_count A N R
  have count := root_count hp odd hk
  have eq : ((range N).filter (fun i => p^k ∣ (A+i)^2+1)) =
      ((range N).filter (fun i => ((A+i:ℕ):ZMod (p^k)) ∈ R)) := by
    ext i
    simp only [mem_filter,R,mem_univ,true_and]
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [add_eq_zero_iff_eq_neg]
  exact eq ▸ fromR.trans (Nat.mul_le_mul_right _ count)

theorem four_never_divides (n : ℕ) : ¬ 4 ∣ n^2+1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact (by decide : ∀ t : ZMod 4, t^2+1 ≠ 0) n

#print axioms PrimesAndPerfectSquares.PrimitiveFactors.translated_count
#print axioms PrimesAndPerfectSquares.PrimitiveFactors.odd_power_window
#print axioms PrimesAndPerfectSquares.PrimitiveFactors.four_never_divides

end PrimesAndPerfectSquares.PrimitiveFactors
