import Green51CubicSidonSeed
import Green51SidonPartitionThreshold
import Green51SidonDoubleSizes
import Green51CompleteCubeLifts

/-! # Dense doubles at exact square-root cardinality -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green51SidonThinning
open scoped Classical
local notation "F" => ZMod 2

theorem dense_halves {m : ℕ} (hm : 2≤ m) :
    ∃ S A : Finset (Cube (2*m)),unique_pairs S ∧ S.card=2^m ∧ A⊆S ∧ A.card=2^(m-1) ∧
      ∀ E∈({A,S\A}:Finset (Finset (Cube (2*m)))),
        2^(2*m)≤16*(E+E).card ∧ maxCosetDim F (Cube (2*m)) (↑(E+E):Set _)≤rank_cap (2*m) := by
  classical
  obtain ⟨S,sc,sid⟩ := full_cubic_seed (show 0< m by omega)
  obtain ⟨A,sub,card,small,rest⟩ := uniform_partition S sid
  have pow : 2^m=2^(m-1)*2 := by conv_lhs => rw [show m=(m-1)+1 by omega,pow_succ]
  rw [sc,pow,Nat.mul_div_cancel _ (by decide : 0<2)] at card
  have other : (S\A).card=2^(m-1) := by rw [card_sdiff_of_subset sub,sc,card,pow];omega
  have bound (E : Finset (Cube (2*m))) (h : E⊆S) (size : E.card=2^(m-1)) : 2^(2*m)≤16*(E+E).card := by
    have seed := density_floor (subset_unique sid h) (m:=m-1) (by omega) size
    calc
      2^(2*m) = 2^(2*(m-1))*4 := by rw [show 2*m=2*(m-1)+2 by omega,pow_add];norm_num
      _ ≤ _ := by nlinarith
  refine ⟨S,A,sid,sc,sub,card,?_⟩
  intro E hE
  rcases mem_insert.mp hE with h|h
  · subst E
    exact ⟨bound A sub card,small⟩
  · have eq := mem_singleton.mp h
    subst E
    exact ⟨bound _ sdiff_subset other,rest⟩

theorem critical_sets {n : ℕ} (hn : 6≤n) :
    ∃ C : Finset (Cube n),C.card=2^((n+1)/2) ∧ 2^n≤16*(C+C).card ∧
      maxCosetDim F (Cube n) (↑(C+C):Set _)≤rank_cap n+3 := by
  let m := (n-2)/2
  let l := n-2*m
  have hm : 2≤ m := by dsimp [m];omega
  have total : 2*m+l=n := by dsimp [l,m];omega
  obtain ⟨S,A,_,_,_,card,both⟩ := dense_halves hm
  obtain ⟨density,cap⟩ := both A (mem_insert_self ..)
  obtain ⟨C,size,mass,limit⟩ := full_lift l A
  have want : m-1+l=(n+1)/2 := by dsimp [m,l];omega
  rw [card,←pow_add,want] at size
  have large : 2^(2*m+l)≤16*(C+C).card := by
    rw [pow_add,mass]
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (2^l) density
  have hcap : rank_cap (2*m)≤rank_cap (2*m+l) := rank_cap_mono (by omega)
  have last : maxCosetDim F (Cube (2*m+l)) (↑(C+C):Set _)≤rank_cap (2*m+l)+3 :=
    limit.trans (Nat.add_le_add (cap.trans hcap) (by dsimp [l,m];omega))
  have sz : C.card=2^((2*m+l+1)/2) := size.trans (by rw [total])
  exact total ▸ ⟨C,sz,large,last⟩

end Green51SidonThinning

#print axioms Green51SidonThinning.dense_halves
#print axioms Green51SidonThinning.critical_sets
