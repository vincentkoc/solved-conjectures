import TernaryDigitBlocks

/-! Exact generating function for low-digit multiplicities. -/
namespace Arxiv.«2107.12475».DigitFrequency
open Finset

theorem word_generating {R : Type*} [CommSemiring R] (z : R) (k : ℕ) :
    ∑ i : Fin (3^k), z ^ twos k i = (2+z)^k := by
  induction k with
  | zero => simp [twos]
  | succ k ih =>
    let e : (Fin (3^k) × Fin 3) ≃ Fin (3^(k+1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ 3 k).symm)
    have block (i : Fin (3^k)) (j : Fin 3) :
        twos (k+1) (e (i,j)) = (if (j:ℕ)=2 then 1 else 0) + twos k i := by
      change (if ((j:ℕ)+3*i) % 3=2 then 1 else 0) +
        twos k (((j:ℕ)+3*i)/3) = _
      simp [Nat.add_mul_div_left _ _ (by decide : 0<3),Nat.div_eq_of_lt j.isLt,
        Nat.mod_eq_of_lt j.isLt]
    calc
      _ = ∑ v : Fin (3^k) × Fin 3, z ^ twos (k+1) (e v) := (e.sum_comp _).symm
      _ = ∑ i : Fin (3^k), z^twos k i*(2+z) := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro i _
        simp only [block]
        rw [Fin.sum_univ_three]
        norm_num
        ring
      _ = _ := by rw [←sum_mul,ih,pow_succ]

theorem progression_generating {R : Type*} [CommSemiring R] (z : R) (a t u m : ℕ)
    (hu : Nat.Coprime 3 u) :
    ∑ j : Fin (3^m), z^(twos (t+1+m) (term a t u j)) =
      z^twos (t+1) (2^a) * (2+z)^m := by
  let e := Equiv.ofBijective (block a t u m) (block_bijective a t u m hu)
  simp only [count_block,pow_add,←mul_sum]
  congr 1
  exact (e.sum_comp (fun i => z^twos m i)).trans (word_generating z m)

#print axioms Arxiv.«2107.12475».DigitFrequency.word_generating
#print axioms Arxiv.«2107.12475».DigitFrequency.progression_generating
end Arxiv.«2107.12475».DigitFrequency
