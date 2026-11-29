import Green51ColourMarginalLaw
import Green51MultiplicitySamplingTail

/-! # One colouring that preserves all the prescribed sums in every cell -/

open scoped Pointwise

open Finset Real Green35SidonRounding Green50Downsets Green51PopularLayers Green51SparseReliability
open scoped Classical Pointwise
namespace Green51ColouredSubbases

noncomputable def misses {n L : ℕ} (A D : Finset (Cube n)) (f : A → Fin L) (j : ℕ) : ℝ :=
  ∑ i : Fin L,∑ z∈D,if (representatives (cell A f i) z).card<j then 1 else 0

theorem total_misses {n L : ℕ} (A D : Finset (Cube n)) (j : ℕ) :
    (∑ f : A → Fin L,misses A D f j) =
      (L:ℝ)^A.card*(∑ _i : Fin L,∑ z∈D,below A (L:ℝ)⁻¹ z j) := by
  classical
  unfold misses
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro z _
  exact marginal_sum A i (fun B => if (representatives B z).card<j then 1 else 0)

theorem find_colouring {n L : ℕ} (A D : Finset (Cube n)) (j : ℕ) (hL : 0<L)
    (budget : (∑ _i : Fin L,∑ z∈D,below A (L:ℝ)⁻¹ z j)<1) :
    ∃ f : A → Fin L,∀ i z,z∈D → j ≤ (representatives (cell A f i) z).card := by
  classical
  by_contra! none
  have failure (f : A → Fin L) : 1 ≤ misses A D f j := by
    obtain ⟨i,z,hz,low⟩ := none f
    let score (a : Fin L) (v : Cube n) : ℝ :=
      if (representatives (cell A f a) v).card<j then 1 else 0
    have nn (a v) : 0 ≤ score a v := by dsimp [score];split_ifs <;> norm_num
    have hit : score i z=1 := if_pos low
    rw [←hit]
    exact (single_le_sum (fun v (_:v∈D) => nn i v) hz).trans
      (single_le_sum (s:=univ) (f:=fun a => ∑ v∈D,score a v)
        (fun a _ => sum_nonneg fun v _ => nn a v) (mem_univ i))
  have total := sum_le_sum (s:=univ) (fun f _ => failure f)
  rw [total_misses] at total
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow] at total budget
  have pos : 0<(L:ℝ)^A.card := pow_pos (by exact_mod_cast hL) _
  linarith only [total,mul_lt_mul_of_pos_left budget pos]

end Green51ColouredSubbases

#print axioms Green51ColouredSubbases.misses
#print axioms Green51ColouredSubbases.total_misses
#print axioms Green51ColouredSubbases.find_colouring
