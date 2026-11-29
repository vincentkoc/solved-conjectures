import Green51MultiplicativeMenus
import Green51DivisorAnchorIteration
import Green51OneHoleCosetDimension

/-! # Upper Buck density of exact row sizes with few possible root cardinalities -/

open scoped Pointwise

namespace Green51MultiplicativeRootSizes

open Finset Green50Downsets Green51NestedRootSizes Green51BoundaryPairs Green33PeriodicDeficit
open scoped Classical Pointwise

theorem power_anchors (j : ℕ) : Anchors (Capacity (2^j)) := by
  induction j with
  | zero =>
    simp only [pow_zero]
    exact anchors_eventual (L:=9) (fun p h => capacity_one (by omega))
  | succ j ih =>
    rw [pow_succ,mul_comm (2^j) 2]
    apply anchors_multiply ih _ (fun _ => capacity_pos)
    intro a cap
    obtain ⟨L,h⟩ := multiply_capacity cap
    exact ⟨L,fun p hp => (h p hp).1⟩

theorem rich_periodic (t : ℕ) : PeriodicNull (fun k => ¬Rich t k) := by
  let b := max 1 t
  let j := b.log2+1
  have bp : b≠0 := by dsimp [b]; omega
  have lo : t≤2^j := (le_max_right 1 t).trans (Nat.lt_log2_self (n:=b)).le
  have hi : 2^j≤2*max 1 t := by
    dsimp only [j]
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le bp)
  apply anchors_finish (power_anchors j)
  intro a cap
  obtain ⟨L,h⟩ := multiply_capacity cap
  exact ⟨L,fun m hm => (h m hm).2 t lo hi⟩

theorem literal_spectrum (t : ℕ) :
    PeriodicNull (fun k => ¬ ∃ (n : ℕ) (B : Finset (Cube n)) (u : Cube n), u≠0 ∧
      B+B=univ.erase u ∧ B.card=k ∧ 2^n≤16*max 1 t*k ∧
      t≤((univ.filter (fun A : Finset (ZMod 2×Cube n) => A+A=modified B)).image card).card) := by
  apply (rich_periodic t).mono
  intro k bad rich
  obtain ⟨n,B,u,_,_,nz,hole,sz,count,vol⟩ := rich
  exact bad ⟨n,B,u,nz,hole,sz,vol,count⟩

theorem typical_dimensions (t : ℕ) :
    PeriodicNull (fun k => ¬ ∃ (n : ℕ) (B : Finset (Cube n)) (u : Cube n), 2≤n ∧ u≠0 ∧
      B+B=univ.erase u ∧ B.card=k ∧ 2^n≤16*max 1 t*k ∧ t≤(rootSizes B).card ∧
      maxCosetDim (ZMod 2) (ZMod 2×Cube n) (modified B : Set (ZMod 2×Cube n))=n-1) := by
  apply (rich_periodic t).mono
  intro k bad rich
  obtain ⟨n,B,u,hn,_,nz,hole,sz,count,vol⟩ := rich
  refine bad ⟨n,B,u,hn,nz,hole,sz,vol,count,?_⟩
  have h := one_hole_dimension (n-2) (V:=Cube n) (by simp [Cube]; omega) (by
    simp only [Cube,Fintype.card_fun,ZMod.card,Fintype.card_fin]
    have p := Nat.pow_le_pow_right (by decide : 0<2) hn
    omega) B u nz hole
  simpa only [show n-2+1=n-1 by omega] using h

end Green51MultiplicativeRootSizes

#print axioms Green51MultiplicativeRootSizes.power_anchors
#print axioms Green51MultiplicativeRootSizes.rich_periodic
#print axioms Green51MultiplicativeRootSizes.literal_spectrum
#print axioms Green51MultiplicativeRootSizes.typical_dimensions
