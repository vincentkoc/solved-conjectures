import Erdos722UniformRankMatchEnvelope
import Erdos722OddEvenSelfMatches

/-! The uniform bound for labels carrying a block onto itself under a specified nonidentity translation. -/
namespace Erdos722.HigherRegularPacking
open Finset Equiv BlockRefinements RegularPacking
open scoped Classical
noncomputable section

def selfEnvelope (v r k : ℕ) : ℝ :=
  (v.choose r:ℝ)*selfNumerator v k/((k.choose r:ℝ)*v.choose k)

variable {G : Type*} [Group G] [Fintype G]

theorem self_match_envelope {r k : ℕ} (D : Finset (Finset G)) (g : G) (ne : g≠1)
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (rk : r≤k) (room : 2*k≤Fintype.card G) :
    ((D.biUnion (blockHit (fixedBlocks g k))).card:ℝ) ≤
      (Fintype.card G).factorial*selfEnvelope (Fintype.card G) r k := by
  let v := Fintype.card G
  have kr : 0<(k.choose r:ℝ) := by exact_mod_cast Nat.choose_pos rk
  have vk : 0<(v.choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by dsimp [v];omega : k≤v)
  have b : (D.card:ℝ)≤v.choose r/(k.choose r:ℝ) :=
    (le_div_iff₀ kr).mpr (by exact_mod_cast partial_block_count D uniform thin)
  let R := (selfNumerator v k:ℝ)/(v.choose k:ℝ)*v.factorial
  have rate (A : Finset G) (h : A∈D) : ((blockHit (fixedBlocks g k) A).card:ℝ)≤R := by
    rw [self_label_rate g (uniform A h)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast self_block_envelope g ne room)
      vk.le) (Nat.cast_nonneg _)
  calc
    _≤(D.card:ℝ)*R := real_biUnion_card D _ _ rate
    _≤v.choose r/(k.choose r:ℝ)*R := mul_le_mul_of_nonneg_right b (by dsimp [R];positivity)
    _=_ := by dsimp only [R,selfEnvelope,v];ring

#print axioms self_match_envelope
end
end Erdos722.HigherRegularPacking
