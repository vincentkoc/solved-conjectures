import Erdos722RankedPartialDesignPairs
import Erdos722WeightedTranslationMatchRate

/-! A uniform bound for the proportion of labels responsible for a prescribed intersection rank. -/
namespace Erdos722.HigherRegularPacking
open Finset Equiv CyclicPacking RegularPacking
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def pairEnvelope (v r k j : ℕ) : ℝ :=
  ((v.choose r:ℝ)*(v-j).choose (r-j)*overlapNumerator v k j) /
    ((k.choose r:ℝ)*(k-j).choose (r-j)*v.choose k*(v-k).choose (k-j))

def rankMatchLabels (D : Finset (Finset X)) (τ : Perm X) (j : ℕ) :=
  (rankPairs D j).biUnion fun e => labelHits e.1 e.2 τ

theorem rank_match_envelope {r k j : ℕ} (D : Finset (Finset X)) (τ : Perm X) (free : ∀ x,τ x≠x)
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (two : 2≤k) (jr : j≤r) (rk : r≤k) (room : 2*k≤Fintype.card X) :
    ((rankMatchLabels D τ j).card:ℝ) ≤ (Fintype.card X).factorial*pairEnvelope (Fintype.card X) r k j := by
  let v := Fintype.card X
  let F := v.factorial
  let B := (v.choose r:ℝ)/(k.choose r)
  let P := B*k.choose j*(v-j).choose (r-j)/(k-j).choose (r-j)
  let R := (F:ℝ)*overlapNumerator v k j/((v.choose k:ℝ)*k.choose j*(v-k).choose (k-j))
  have bk : 0<(k.choose r:ℝ) := by exact_mod_cast Nat.choose_pos rk
  have bj : 0<(k.choose j:ℝ) := by exact_mod_cast Nat.choose_pos (jr.trans rk)
  have lk : 0<((k-j).choose (r-j):ℝ) := by exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right rk _)
  have vk : 0<(v.choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by dsimp [v];omega : k≤v)
  have vj : 0<((v-k).choose (k-j):ℝ) := by exact_mod_cast Nat.choose_pos (by dsimp [v];omega : k-j≤v-k)
  have bnd : (D.card:ℝ)≤B := (le_div_iff₀ bk).mpr (by exact_mod_cast partial_block_count D uniform thin)
  have pairs : ((rankPairs D j).card:ℝ)≤P := by
    apply (le_div_iff₀ lk).mpr
    have raw := rank_pair_count D uniform thin jr
    calc
      _≤D.card*((k.choose j:ℝ)*(v-j).choose (r-j)) := by exact_mod_cast raw
      _≤B*((k.choose j:ℝ)*(v-j).choose (r-j)) := mul_le_mul_of_nonneg_right bnd (by positivity)
      _=_ := (mul_assoc ..).symm
  have rate (e) (he : e∈rankPairs D j) : ((labelHits e.1 e.2 τ).card:ℝ)≤R := by
    obtain ⟨both,rank⟩ := mem_filter.mp he
    obtain ⟨a,b⟩ := mem_product.mp both
    apply (le_div_iff₀ (mul_pos (mul_pos vk bj) vj)).mpr
    have raw := weighted_match_bound τ free two (uniform _ a) (uniform _ b) rank
    dsimp only [F]
    rw [mul_comm]
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using (Nat.cast_le (α:=ℝ)).mpr raw
  have non : 0≤R := by dsimp [R];positivity
  calc
    _≤((rankPairs D j).card:ℝ)*R := real_biUnion_card _ _ _ rate
    _≤P*R := mul_le_mul_of_nonneg_right pairs non
    _=_ := by
      change P*R=(F:ℝ)*pairEnvelope v r k j
      dsimp only [P,B,R,pairEnvelope]
      field_simp

#print axioms rank_match_envelope
end
end Erdos722.HigherRegularPacking
