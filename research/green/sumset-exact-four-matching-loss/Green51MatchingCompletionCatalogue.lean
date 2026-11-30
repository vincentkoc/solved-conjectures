import Green51FourthCoordinateCompletions
import Green51MatchingNineScoreMasks

/-! # The finite catalogue of first three coordinates in a subcritical code -/

open scoped Pointwise

open Green51MatchingParityExtremum
namespace Green51ExactFourMatchingLoss

def key (x : Mask) := 32768*(cost x).toNat+x.toNat

theorem key_mono {a b : Mask} (h : key a≤ key b) : (cost a).toNat≤(cost b).toNat := by
  have ha : a.toNat<32768 := a.isLt
  have hb : b.toNat<32768 := b.isLt
  unfold key at h
  omega

def firstPool := stars++pairs

def optimalPrefix (a b c : ℕ) : Bool :=
  (a==0) && (((b==0) && (c==0 || c==6)) || ((b==3) && (c==3)) || ((b==6) && (c==6)))

def target (a b c : Mask) : ℕ :=
  if optimalPrefix (cost a).toNat (cost b).toNat (cost c).toNat then 18 else 19

def test (a b c : Mask) : Bool :=
  let s := (cost a).toNat+(cost b).toNat+(cost c).toNat
  if key a≤ key b ∧ key b≤ key c ∧ s+(cost c).toNat<target a b c then
    scan a b c (target a b c-s)==0 else true

def passes (a : Mask) := cheap.all (fun b =>
  if key a≤key b ∧ (cost a).toNat+3*(cost b).toNat≤18 then thirdPool.all (test a b) else true)

theorem test_impossible {a b c d : Mask} (ok : admissible a b c d=true)
    (ab : key a≤ key b) (bc : key b≤ key c) (cd : key c≤ key d) (h : test a b c=true) :
    target a b c≤(cost a).toNat+(cost b).toNat+(cost c).toNat+(cost d).toNat := by
  by_contra! low
  have le := key_mono cd
  have small : (cost a).toNat+(cost b).toNat+(cost c).toNat+(cost c).toNat<target a b c := by omega
  simp only [test,ab,bc,small,and_self,if_true,beq_iff_eq] at h
  have lower := low_impossible h ok
  omega

theorem catalogue_inputs {a b c d : Mask} (ab : key a≤ key b) (bc : key b≤ key c) (cd : key c≤ key d)
    (low : (cost a).toNat+(cost b).toNat+(cost c).toNat+(cost d).toNat≤18) :
    a∈firstPool ∧ b∈cheap ∧ c∈thirdPool := by
  have l := key_mono ab
  have m := key_mono bc
  have r := key_mono cd
  exact ⟨List.mem_append.mpr ((cheap_masks a).2.1 (show (cost a).toNat<6 by omega)),
    (cheap_masks b).2.2 (show (cost b).toNat<7 by omega),third_pool c (by omega)⟩

end Green51ExactFourMatchingLoss

#print axioms Green51ExactFourMatchingLoss.key_mono
#print axioms Green51ExactFourMatchingLoss.test_impossible
#print axioms Green51ExactFourMatchingLoss.catalogue_inputs
