import Green51OneHoleDoubling
import Green51ExplicitFibreSizes
import Green51OneHoleExtensions

/-! # All cardinalities between a one-hole row and a maximal transversal -/

open scoped Pointwise

namespace Green51PossibleRootFibres

open Finset Green50Downsets Green51SparseRootEntropy Green51HyperplaneRoots
open scoped Classical Pointwise

def CubeRow (n c : ℕ) : Prop :=
  ∃ (C : Finset (Cube n)) (u : Cube n), C.card=c ∧ (0:Cube n)∈C ∧ u≠0 ∧ C+C=univ.erase u

theorem grow_row {n c d : ℕ} (row : CubeRow n c) (lo : c≤d) (hi : 2*d≤2^n) : CubeRow n d := by
  obtain ⟨C,u,cc,z,nz,hole⟩ := row
  have miss : u∉C+C := by simp [hole]
  obtain ⟨J,sub,avoid,size⟩ := maximal_row nz miss
  have cube : Fintype.card (Cube n)=2^n := by simp [Cube]
  obtain ⟨T,CT,TJ,sz⟩ := exists_subsuperset_card_eq sub (show C.card≤d by omega) (show d≤J.card by omega)
  exact ⟨T,u,sz,CT z,nz,monotone_hole hole avoid CT TJ⟩

theorem double_cube_row {n c : ℕ} (row : CubeRow n c) (two : 1<c) : CubeRow (n+1) (2*c) := by
  obtain ⟨C,u,cc,z,nz,hole⟩ := row
  let T := slab C (swapZero C u)
  obtain ⟨sz,zt,sq⟩ := doubled_row nz z (cc ▸ two) hole
  let e := (LinearEquiv.ofFinrankEq (R:=ZMod 2) (ZMod 2 × Cube n) (Cube (n+1)) (by
    simp [Cube,Module.finrank_prod,Nat.add_comm])).toAddEquiv
  refine ⟨T.image e,e (0,u),?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ e.injective]; exact sz.trans (congrArg (2*·) cc)
  · simpa only [map_zero] using mem_image_of_mem e zt
  · exact e.map_ne_zero_iff.mpr (fun h => nz (congrArg Prod.snd h))
  · rw [←image_add,show T+T=univ.erase (0,u) from sq,image_erase e.injective,image_univ_of_surjective e.surjective]

theorem quarter_sizes (n : ℕ) : CubeRow (6+n) (16*2^n) := by
  induction n with
  | zero => simpa using (show CubeRow 6 16 from ⟨_,_,seed16_hole⟩)
  | succ n ih =>
    have h := double_cube_row ih (by have := Nat.two_pow_pos n; omega)
    simpa only [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_assoc] using h

theorem cube_examples {c : ℕ} (poss : c=4 ∨ c=8 ∨ 10≤c) : ∃ n, 0<n ∧ 2^n≤4*c ∧ CubeRow n c := by
  rcases poss with rfl|rfl|hc
  · exact ⟨3,by decide,by decide,_,_,seed4_hole⟩
  · exact ⟨4,by decide,by decide,_,_,seed8_hole⟩
  by_cases small : c≤16
  · have base : CubeRow 5 10 := ⟨_,_,seed10_hole⟩
    exact ⟨5,by decide,by omega,grow_row base hc (by omega)⟩
  let m := Nat.log2 c-4
  have lc : 4≤Nat.log2 c := by
    exact (Nat.le_log2 (by omega : c≠0)).mpr (by omega)
  have e : m+4=Nat.log2 c := by omega
  have left := Nat.log2_self_le (show c≠0 by omega)
  have right := Nat.lt_log2_self (n:=c)
  rw [←e,pow_add] at left
  rw [←e,pow_succ,pow_add] at right
  refine ⟨6+m,by omega,by rw [pow_add]; omega,grow_row (quarter_sizes m) (by omega) ?_⟩
  rw [pow_add]; omega

end Green51PossibleRootFibres

#print axioms Green51PossibleRootFibres.CubeRow
#print axioms Green51PossibleRootFibres.grow_row
#print axioms Green51PossibleRootFibres.double_cube_row
#print axioms Green51PossibleRootFibres.quarter_sizes
#print axioms Green51PossibleRootFibres.cube_examples
