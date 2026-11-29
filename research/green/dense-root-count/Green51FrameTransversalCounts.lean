import Green51NonzeroBlockProfiles
import Green51RootFibreFrames

/-! # Counting large and half-sized transversals of a rank-three subspace -/

open scoped Pointwise

namespace Green51ExceptionalRoots
open Green51DirectionCounts Finset
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

noncomputable def transversals (g : V×V×V) (d : ℕ) := univ.filter fun D : Finset V =>
  (∀ x : {s : ZMod 2×ZMod 2×ZMod 2 // s≠0}, space g.1 g.2.1 g.2.2 x.val∉D+D) ∧ D.card=d

theorem transversal_count {m : ℕ} (ord : Fintype.card V=8*m) (g : V×V×V)
    (inj : Function.Injective (space g.1 g.2.1 g.2.2)) (d : ℕ) :
    (transversals g d).card=m.choose d*8^d := by
  obtain ⟨b,cb,ct⟩ := block_profile (space g.1 g.2.1 g.2.2) inj d
  have card8 : Fintype.card (ZMod 2×ZMod 2×ZMod 2)=8 := by simp [Fintype.card_prod,ZMod.card]
  rw [card8] at cb ct
  exact (show b=m by omega) ▸ ct

noncomputable def frameRows (g : V×V×V) (m : ℕ) : Finset (Finset V) :=
  if Function.Injective (space g.1 g.2.1 g.2.2) then
    transversals g m ∪ (range (m/2+1)).biUnion (transversals g) else ∅

theorem frameRows_card (g : V×V×V) {m : ℕ} (ord : Fintype.card V=8*m) :
    (frameRows g m).card≤8^m+(m/2+1)*2^m*8^(m/2) := by
  by_cases inj : Function.Injective (space g.1 g.2.1 g.2.2)
  · rw [frameRows,if_pos inj]
    have each (d : ℕ) (hd : d∈range (m/2+1)) : (transversals g d).card≤2^m*8^(m/2) := by
      rw [transversal_count ord g inj]
      exact Nat.mul_le_mul (Nat.choose_le_two_pow ..) (Nat.pow_le_pow_right (by decide) (by simpa using hd))
    have small := (card_biUnion_le (s:=range (m/2+1)) (t:=transversals g)).trans (sum_le_sum each)
    have full : (transversals g m).card=8^m := by simp [transversal_count ord g inj]
    exact (card_union_le ..).trans (by simpa [full,Nat.mul_assoc] using Nat.add_le_add_left small (transversals g m).card)
  · simp [frameRows,inj]

theorem in_frameRows {g : V×V×V} {m : ℕ} (inj : Function.Injective (space g.1 g.2.1 g.2.2))
    {D : Finset V} (avoid : ∀ x : {s : ZMod 2×ZMod 2×ZMod 2 // s≠0}, space g.1 g.2.1 g.2.2 x.val∉D+D)
    (size : D.card=m ∨ 2*D.card≤m) : D∈frameRows g m := by
  rw [frameRows,if_pos inj]
  have hit : D∈transversals g D.card := mem_filter.mpr ⟨mem_univ _,avoid,rfl⟩
  rcases size with eq|le
  · exact mem_union_left _ (eq ▸ hit)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨D.card,mem_range.mpr (by omega),hit⟩)

end Green51ExceptionalRoots

#print axioms Green51ExceptionalRoots.transversals
#print axioms Green51ExceptionalRoots.transversal_count
#print axioms Green51ExceptionalRoots.frameRows
#print axioms Green51ExceptionalRoots.frameRows_card
#print axioms Green51ExceptionalRoots.in_frameRows
