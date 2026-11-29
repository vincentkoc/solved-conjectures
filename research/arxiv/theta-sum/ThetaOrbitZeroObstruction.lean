import ThetaHalfOrbitThirtyTwo

/-! The remaining class modulo eight and examples distinguishing the two lifts of zero modulo sixteen. -/
namespace Arxiv.«2501.03234».ThetaOrbitZeroObstruction
open ThetaDiagonal ThetaHalfOrbitSigns ThetaHalfOrbitTerms ThetaHalfOrbitThirtyTwo
noncomputable section
variable {p m k : ℕ} [Fact p.Prime] [NeZero m]

def obstruction (k m : ℕ) [NeZero m] (g : U p) : ℤ :=
  let f : ZMod m → ℤ := bits g
  k+moment f+count f*(count f+1)-2*((k:ℤ)*count f+overlap m g)

theorem lift {g : U p} (hg : orderOf g=2*m) (hp : p=2*m+1) (hk : m=4*k) :
    S p ≡ 8*obstruction k m g [ZMOD 32] := by
  have H := ThetaHalfOrbitThirtyTwo.original hg hp
  rw [show residue m g=8*obstruction k m g by
    unfold residue obstruction
    have e : (m:ℤ)=4*k := by exact_mod_cast hk
    simp only [e];ring] at H
  exact H

theorem conditions {g : U p} (hg : orderOf g=2*m) (hp : p=2*m+1) (hk : m=4*k) :
    (32∣S p ↔ 4∣obstruction k m g) ∧
    (obstruction k m g % 4=2 → 16≤|S p|) := by
  have H := lift hg hp hk
  unfold Int.ModEq at H
  constructor
  · omega
  · intro h
    rw [le_abs];omega

theorem for_prime (p : ℕ) [Fact p.Prime] (hp : p%8=1) :
    ∃ k m : ℕ,∃ _ : NeZero m, p=8*k+1 ∧ m=4*k ∧
      ∃ g : U p,orderOf g=2*m ∧ S p ≡ 8*obstruction k m g [ZMOD 32] := by
  let k := p/8
  let m := 4*k
  have hk : p=8*k+1 := by dsimp [k];omega
  have H := (Fact.out : p.Prime).two_le
  have hm : 0 < m := by dsimp [m];omega
  let : NeZero m := ⟨hm.ne'⟩
  have hp' : p=2*m+1 := by dsimp [m];omega
  obtain ⟨g,hg⟩ := generator hp'
  exact ⟨k,m,inferInstance,hk,rfl,g,hg,lift hg hp' rfl⟩

#print axioms lift
#print axioms conditions
#print axioms for_prime
end
end Arxiv.«2501.03234».ThetaOrbitZeroObstruction
