import Green51OmissionUpperRecursion
import Green51AdjacentOmissionLayers
import Green51OmissionGrowthRatios

/-! # A relative upper recursion for fixed-size omission probabilities -/

open scoped Pointwise

open Finset Green51PartitionFailure
open scoped Classical Pointwise
namespace Green51BalancedOmissions
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V] [Fintype V]

theorem relative_count_step (A T : Finset V) (nz : 0∉T) {k j : ℕ} (room : (T.card+1)*k < A.card)
    (two : 2 ≤ j) (fits : j ≤ k) :
    let r : ℝ := T.card
    let a : ℝ := A.card
    let N : ℝ := Fintype.card V
    let D := a-(r+1)*k
    ((avoiding A T (j+1)).card:ℝ)*(j+1) ≤ (avoiding A T j).card*
      (a-j-r*j+r*(N-a)*j/D+r^2*N*j^2/D^2) := by
  intro r a N D
  let u (i : ℕ) : ℝ := (avoiding A T i).card
  have cap : A.card ≤ Fintype.card V := card_le_univ A
  have dp : 0<D := by dsimp [D,a,r];apply sub_pos.mpr;exact_mod_cast room
  have sr : 0 ≤ r*(N-a) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by dsimp only [a,N];exact_mod_cast cap))
  have nr : 0 ≤ r^2*N := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have h1 := (Nat.cast_le (α:=ℝ)).mpr (adjacent_counts A T nz room (by omega : 1≤j) fits)
  have h2 := (Nat.cast_le (α:=ℝ)).mpr (pair_counts A T nz room two fits)
  push_cast [Nat.cast_sub room.le] at h1 h2
  have first : u (j-1) ≤ u j*j/D := (le_div_iff₀ dp).mpr h1
  have second : u (j-2) ≤ u j*j^2/D^2 := (le_div_iff₀ (sq_pos_of_pos dp)).mpr h2
  have bound := (Nat.cast_le (α:=ℝ)).mpr (upper_extension_count A T nz j)
  push_cast [Nat.cast_sub cap] at bound
  change u (j+1)*((j:ℝ)+1)+u j*((j:ℝ)+r*j) ≤ u j*a+r*((N-a)*u (j-1))+r*(r*(N*u (j-2))) at bound
  change u (j+1)*_ ≤ u j*_
  calc _ ≤ u j*a+(r*(N-a))*u (j-1)+(r^2*N)*u (j-2)-u j*((j:ℝ)+r*j) := by nlinarith only [bound]
       _ ≤ u j*a+(r*(N-a))*(u j*j/D)+(r^2*N)*(u j*j^2/D^2)-u j*((j:ℝ)+r*j) := by gcongr
       _ = _ := by ring

theorem normalized_step {a b B B' N j r E : ℝ} (hn : 0 < N-j) (hj : 0 < j+1)
    (bpos : 0 < B) (bp : 0<B') (bin : B'*(j+1)=B*(N-j))
    (bound : b*(j+1) ≤ a*(N-j-r*j+E)) :
    b/B' ≤ a/B*(1-r*j/(N-j)+E/(N-j)) := by
  apply (div_le_iff₀ bp).mpr
  calc b ≤ a*(N-j-r*j+E)/(j+1) := (le_div_iff₀ hj).mpr bound
       _ = _ := by
         have ne : j+1≠0 := hj.ne'
         have eqB : B'=B*(N-j)/(j+1) := (eq_div_iff ne).mpr bin
         rw [eqB]
         field_simp [ne,hn.ne',bpos.ne'] <;> ring

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.relative_count_step
#print axioms Green51BalancedOmissions.normalized_step
