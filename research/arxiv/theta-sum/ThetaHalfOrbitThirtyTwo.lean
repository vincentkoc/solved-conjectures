import ThetaHalfOrbitExpansion
import ThetaHalfOrbitSigns

/-! The canonical prime theta sum modulo 32 from three counts along a single half-orbit. -/
namespace Arxiv.«2501.03234».ThetaHalfOrbitThirtyTwo
open Finset ThetaDiagonal ThetaHalfOrbitCarry ThetaHalfOrbitTerms ThetaHalfOrbitExpansion ThetaHalfOrbitSigns
noncomputable section
variable {p m : ℕ} [Fact p.Prime] [NeZero m]

def bits (g : U p) (i : ZMod m) : ℤ := bit (g^i.val)
def overlap (m : ℕ) [NeZero m] (g : U p) : ℤ := ∑ i : ZMod m,bit (g^i.val)*bit ((g^i.val)^2)
def residue (m : ℕ) [NeZero m] (g : U p) : ℤ :=
  let f : ZMod m → ℤ := bits g
  2*m+8*(moment f+count f*(count f+1)-2*overlap m g)-4*m*count f

private theorem agreement {g : U p} (hg : orderOf g=2*m) (ho : p%2=1) :
    adjusted (bits g : ZMod m → ℤ) ≡ overlap m g [ZMOD 2] := by
  apply Int.ModEq.sum;intro i _
  change wrap i i*bit (g^i.val)+bit (g^i.val)*bit (g^(i+i).val) ≡
    bit (g^i.val)*bit ((g^i.val)^2) [ZMOD 2]
  rw [mul_comm (wrap i i),←mul_add,pow_two]
  apply Int.ModEq.mul_left
  have h := carry_product hg ho i i
  simp_rw [sign_bit] at h
  by_cases e : i.val+i.val < m
  · simp [carry,wrap,e,not_le.mpr e] at h ⊢
    unfold Int.ModEq
    omega
  · simp [carry,wrap,e,le_of_not_gt e] at h ⊢
    unfold Int.ModEq
    omega

theorem original {g : U p} (hg : orderOf g=2*m) (hp : p=2*m+1) :
    S p ≡ residue m g [ZMOD 32] := by
  let f : ZMod m → ℤ := bits g
  have ht := ThetaHalfOrbitExpansion.original f (fun i => bit_sq _)
  rw [matrix hg hp]
  apply ht.trans
  have hh := agreement hg (by omega : p%2=1)
  have h16 : 16*adjusted f ≡ 16*overlap m g [ZMOD 32] := hh.mul_left' (c:=16)
  let z := 2*(m:ℤ)+8*(moment f+count f*(count f+1))-4*m*count f
  have H := (Int.ModEq.refl z).sub h16
  unfold residue
  change 2*(m:ℤ)+8*(moment f+count f*(count f+1)-2*adjusted f)-4*m*count f ≡
    2*(m:ℤ)+8*(moment f+count f*(count f+1)-2*overlap m g)-4*m*count f [ZMOD 32]
  dsimp [z] at H
  convert H using 1 <;> ring

theorem generator (hp : p=2*m+1) : ∃ g : U p,orderOf g=2*m := by
  obtain ⟨g,hg⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α:=U p)).mp inferInstance
  refine ⟨g,?_⟩
  rw [hg,Nat.card_eq_fintype_card,ZMod.card_units]
  omega

theorem zero_test {g : U p} (hg : orderOf g=2*m) (hp : p=2*m+1) :
    32∣S p ↔ 32∣residue m g := by
  have h := original hg hp
  unfold Int.ModEq at h
  simp only [Int.dvd_iff_emod_eq_zero,h]

#print axioms original
#print axioms generator
#print axioms zero_test
end
end Arxiv.«2501.03234».ThetaHalfOrbitThirtyTwo
