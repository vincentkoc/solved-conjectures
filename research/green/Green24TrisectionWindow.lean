import Green24AffineEndpointCount

/-! # A four-point test for the residue-compatible endpoint bound -/

namespace Green24TrisectionWindow

open Finset Green24AffineEndpointCount

def sites (a b c d : ℤ) : Finset ℤ := {a,b,c,d}

/-- The orientation of a charged pair determines which half of the window
may contain its first endpoint. Each pair can then be charged at most twice. -/
def aligned (a b c d x z : ℤ) : Prop :=
  (x < z ∧ (x=a ∨ x=b)) ∨ (z < x ∧ (x=c ∨ x=d))

theorem four_sites {a b c d : ℤ} (ab : a < b) (bc : b < c) (cd : c < d)
    (closed : ∀ x ∈ sites a b c d, ∀ z ∈ sites a b c d, aligned a b c d x z →
      (z-x)%3=0 → third x z ∈ sites a b c d) :
    b-a=c-b ∧ c-b=d-c := by
  let S := sites a b c d
  have keep {x z : ℤ} (hx : x ∈ S) (hz : z ∈ S)
      (orient : aligned a b c d x z) (modulo : x%3=z%3) :
      third x z=a ∨ third x z=b ∨ third x z=c ∨ third x z=d := by
    have h := closed x hx z hz orient (by omega)
    simpa [sites] using h
  have ma : a ∈ S := by simp [S,sites]
  have mb : b ∈ S := by simp [S,sites]
  have mc : c ∈ S := by simp [S,sites]
  have md : d ∈ S := by simp [S,sites]
  have collision : a%3=b%3 ∨ a%3=c%3 ∨ a%3=d%3 ∨ b%3=c%3 ∨ b%3=d%3 ∨ c%3=d%3 := by omega
  rcases collision with h|h|h|h|h|h
  · have e := keep ma mb (Or.inl ⟨ab,Or.inl rfl⟩) h
    unfold third at e
    omega
  · have e := keep ma mc (Or.inl ⟨ab.trans bc,Or.inl rfl⟩) h
    have f := keep mc ma (Or.inr ⟨ab.trans bc,Or.inl rfl⟩) h.symm
    unfold third at e f
    omega
  · have e := keep ma md (Or.inl ⟨(ab.trans bc).trans cd,Or.inl rfl⟩) h
    have f := keep md ma (Or.inr ⟨(ab.trans bc).trans cd,Or.inr rfl⟩) h.symm
    unfold third at e f
    omega
  · have e := keep mb mc (Or.inl ⟨bc,Or.inr rfl⟩) h
    unfold third at e
    omega
  · have e := keep mb md (Or.inl ⟨bc.trans cd,Or.inr rfl⟩) h
    have f := keep md mb (Or.inr ⟨bc.trans cd,Or.inr rfl⟩) h.symm
    unfold third at e f
    omega
  · have e := keep md mc (Or.inr ⟨cd,Or.inr rfl⟩) h.symm
    unfold third at e
    omega

end Green24TrisectionWindow

#print axioms Green24TrisectionWindow.sites
#print axioms Green24TrisectionWindow.aligned
#print axioms Green24TrisectionWindow.four_sites
