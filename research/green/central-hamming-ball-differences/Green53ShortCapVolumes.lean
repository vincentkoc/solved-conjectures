import Green53TypicalCoordinateBases
import Green53HalfPairCoordinates

/-! # Quarter-exponential bounds for short supports and almost antipodal directions -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements
open scoped Classical

local notation "F" => ZMod 2

def small_subsets (J : Type*) [Fintype J] [DecidableEq J] (D : ℕ) : Finset (Finset J) :=
  univ.filter fun T => T.card≤D

theorem small_subset_volume {J : Type*} [Fintype J] [DecidableEq J] (K n D s : ℕ)
    (len : Fintype.card J ≤ (K+1)*n) (logsize : 16*(K+1) ≤ 2^s) (degree : 16*(s*D) ≤ n) :
    (small_subsets J D).card ≤ 2^(n/4+1)+1 := by
  classical
  let a := 4*(K+1)
  let m := n/4+1
  have room : Fintype.card J ≤ Fintype.card (Fin a × Fin m) := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    have bump := Nat.mul_le_mul_left (K+1) (show n ≤ 4*m by dsimp [m]; omega)
    exact len.trans (by dsimp [a]; nlinarith)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le room
  have comp : (small_subsets J D).card ≤ (insert ∅ (short_supports a m D)).card := by
    apply card_le_card_of_injOn (Finset.map e)
    · intro T hT
      by_cases zero : T=∅
      · simp [zero]
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,(nonempty_iff_ne_empty.mpr zero).map,
          by simpa using (mem_filter.mp hT).2⟩)
    · intro p _ q _ eqn
      exact Finset.map_injective e eqn
  have bound := short_support_exponent a m D s (by dsimp [a]; omega) (by dsimp [m]; omega)
  have cap : (short_supports a m D).card ≤ 2^m := bound.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  exact comp.trans ((card_insert_le ..).trans (Nat.add_le_add_right cap 1))

def near_words (n r : ℕ) : Finset (Cube n) :=
  univ.filter fun y => (univ.filter fun j => y j=0).card < r

theorem zeros_determine (n : ℕ) : Function.Injective (fun y : Cube n => univ.filter fun j => y j=0) := by
  intro x y eqn
  funext j
  have h := Finset.ext_iff.mp eqn j
  simp only [mem_filter,mem_univ,true_and] at h
  exact (show ∀ a b : F, (a=0 ↔ b=0) → a=b from by decide) _ _ h

theorem near_volume {n r D : ℕ} (small : r ≤ D) :
    (near_words n r).card ≤ (small_subsets (Fin n) D).card := by
  apply card_le_card_of_injOn (fun y : Cube n => univ.filter fun j => y j=0)
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.le.trans small⟩
  · exact (zeros_determine n).injOn

end Green53PairedComplements

#print axioms Green53PairedComplements.small_subsets
#print axioms Green53PairedComplements.small_subset_volume
#print axioms Green53PairedComplements.near_words
#print axioms Green53PairedComplements.zeros_determine
#print axioms Green53PairedComplements.near_volume
