import CunninghamBranchingNodes
import CunninghamAffineParameterMask

/-! The presieve can force every unselected node of a growing binary tree
to be composite while preserving the admissibility of the selected rows. -/
namespace CunninghamChain.Branching
open Finset

def depth (z : ℕ) := Nat.log 2 z / 4

def Admissible (J : Finset Node) := ∀ p : ℕ, p.Prime → ∃ n : ℕ,∀ u∈J,¬p∣value n u

noncomputable def index {J : Finset Node} (j : Fin J.card) : J :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm j

theorem index_inj (J : Finset Node) : Function.Injective (fun j : Fin J.card => (index j:Node)) :=
  Subtype.val_injective.comp (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm.injective

private theorem row_bounds {u : Node} {H : ℕ} (h : u∈tree H) :
    0<slope u ∧ slope u≤2^H ∧ shift u≤2^(H+1) := by
  obtain ⟨dep,valid⟩ := mem_tree.mp h
  have sl := Nat.pow_le_pow_right (by decide : 0<2) dep
  change u.2<2^u.1 at valid
  exact ⟨by unfold slope;positivity,sl,by unfold shift;rw [pow_succ];omega⟩

private theorem room {k z : ℕ} (hz : 0<z) (hi : k+2≤depth z) :
    2^(2*depth z)+(k+1)*(2*depth z+2)≤z := by
  let H := depth z
  have lo : 4*H≤Nat.log 2 z := by dsimp [H,depth];omega
  have high : 2^(4*H)≤z := (Nat.pow_le_pow_right (by decide) lo).trans (Nat.pow_log_le_self 2 hz.ne')
  have two := Nat.lt_two_pow_self (n:=H)
  have ksmall : k+1≤2^H := by change k+2≤H at hi;omega
  have plus : 2*H+2≤2*2^H := by omega
  have cost := Nat.mul_le_mul ksmall plus
  have hh : 2≤(2:ℕ)^H := by change k+2≤H at hi;omega
  change 2^(2*H)+(k+1)*(2*H+2)≤z
  rw [show 4*H=H*4 by ring,pow_mul] at high
  rw [show 2*H=H*2 by ring,pow_mul]
  have large : 3≤(2^H)^2 := by nlinarith [Nat.mul_le_mul hh hh]
  have multiple := Nat.mul_le_mul_right ((2^H)^2) large
  nlinarith

theorem tree_residue (J : Finset Node) (W : ℕ) (wp : 0<W) (adm : Admissible J)
    (within : J⊆tree (depth W.primeFactors.card)) (big : J.card+2≤depth W.primeFactors.card) :
    ∃ v : ℕ, (∀ j : Fin J.card, (value v (index j).val).Coprime W) ∧
      ∀ n, W<n → n ≡ v [MOD W] → ∀ u∈tree (depth W.primeFactors.card), u∉J → ¬(value n u).Prime := by
  classical
  let H := depth W.primeFactors.card
  let F := tree H \ J
  let a := fun j : Fin J.card => slope (index j).val
  let c := fun j : Fin J.card => shift (index j).val
  have nz : 0<W.primeFactors.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at big
    simp [depth] at big
  have cap := room nz big
  have size : F.card+(J.card+1)*(2*H+2)≤W.primeFactors.card := by
    exact (Nat.add_le_add_right ((card_le_card sdiff_subset).trans (tree_size H)) _).trans cap
  have valid (u : Node) (hu : u∈F) : 0<slope u ∧ slope u≤2^(2*H+2) ∧
      ∀ j, slope u*c j≤2^(2*H+2) ∧ a j*shift u≤2^(2*H+2) ∧ slope u*c j≠a j*shift u := by
    obtain ⟨hit,miss⟩ := mem_sdiff.mp hu
    obtain ⟨pos,sl,sh⟩ := row_bounds hit
    refine ⟨pos,sl.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
    intro j
    obtain ⟨_,sj,cj⟩ := row_bounds (within (index j).property)
    have sm : 2^H*2^(H+1)≤(2:ℕ)^(2*H+2) := by
      rw [←pow_add];apply Nat.pow_le_pow_right (by decide);omega
    exact ⟨(Nat.mul_le_mul sl cj).trans sm,(Nat.mul_le_mul sj sh).trans sm,
      distinct_rows (fun e => miss (e ▸ (index j).property))⟩
  obtain ⟨v,unit,blocked⟩ := AffineMask.affine_supported_mask W wp a c F slope shift _ size
    (fun p pp => by obtain ⟨n,h⟩ := adm p pp;exact ⟨n,fun j => h _ (index j).property⟩) valid
  exact ⟨v,unit,fun n high same u hit miss => blocked n high same u (mem_sdiff.mpr ⟨hit,miss⟩)⟩

#print axioms tree_residue
end CunninghamChain.Branching
